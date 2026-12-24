"""Build and check the Lean modules in a fresh temporary directory.
Use the pinned Lean version with LEAN_PATH pointing to the compiled openai/math (OAI) and Mathlib
libraries, and EDWARDS pointing to lean/OAI/NumberTheory/Beal/Edwards of the pinned openai/math source.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")
from pathlib import Path
import os,sys,shutil,time,tempfile,subprocess,re,concurrent.futures
from chunks import cuts
from render import generate
here=Path(__file__).resolve().parent
acquired=os.environ['LEAN_PATH']
threads=min(int(os.environ.get('WORKERS','16')),16)
assert threads>=1 and os.environ.get("EDWARDS")
tic=time.monotonic()
reports={}

def compile_check(name):
    assert name.isidentifier()
    leaf=build/(name+'.lean')
    assert leaf.is_file()
    text=leaf.read_text()
    assert not re.search(r'\b(sorry|axiom|native_decide|admit|unsafe|run_tac)\b',text),name
    commands=[
        ['lean','-j2','-DautoImplicit=false','-o',name+'.olean',name+'.lean'],
        ['leanchecker','-v',name]]
    logs=[]
    for cmd in commands:
        result=subprocess.run(cmd,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        assert result.returncode==0 and not re.search(r'warning:|error:|sorryAx|Lean\.ofReduce(Bool|Nat)',result.stdout), (name,result.stdout[-800:])
        logs.append(result.stdout)
    assert 'replaying '+name in logs[1]
    reports[name]=logs[0]
    print('replaying',name,round(time.monotonic()-tic,1),flush=True)

def chain(modules):
    for name in modules:
        compile_check(name)
def batch(modules):
    with concurrent.futures.ThreadPoolExecutor(max_workers=threads) as pool:
        list(pool.map(compile_check,modules))

def claims(log,group):
    for name in group:
        expected=f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        assert expected in reports[log],(name,reports[log])
        print(expected)

if __name__=='__main__':
    version=subprocess.check_output(['lean','--version'],text=True)
    assert '4.34.1' in version
    print(version.strip())
    with tempfile.TemporaryDirectory() as tmp:
        base=Path(tmp)
        build=base/'lean';build.mkdir()
        env=dict(os.environ,LEAN_NUM_THREADS='16',LEAN_PATH=str(build)+os.pathsep+acquired)
        for name in ['adapt.py','chunks.py','upstream.json']:
            shutil.copyfile(here/name,base/name)
        subprocess.run([sys.executable,str(base/'adapt.py'),os.environ['EDWARDS']],check=True)
        regen=sorted(build.glob('*.lean'))
        assert len(regen)==7+len(cuts)-1
        for path in regen:
            assert path.read_bytes()==(here/path.name).read_bytes(),path
        print('Matched',len(regen),'sources against the transformation',flush=True)
        generate(build)
        for p in here.glob('*.lean'):
            if (build/p.name).exists():
                assert p.read_bytes()==(build/p.name).read_bytes()
            else:
                shutil.copyfile(p,build/p.name)
        q=['Ed9'+x for x in 'Base Near Far Data Packets Content Orbit Input Second Finite Arch Height'.split()]
        h=['Hx'+x for x in 'Base Near First Rise Packet Orbit Family Finite Arch Height'.split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=min(4,threads)) as pool:
            fs=[pool.submit(chain,t) for t in [q+h,['HxPratt','HxPrattOk'],['HxSpec','HxDescent']]]
            for f in fs:
                f.result()
        files=sorted(p.stem for p in build.glob('HxLeaf*.lean'))
        assert files
        batch(files)
        chain(['HxHints','HxSift','HxSiftOk','HxSearch','HxBatch'])
        batch(['HxZero']+['HxSlice'+str(i) for i in range(len(cuts)-1)])
        chain(['HxVerify','HxSound','HxCert','HxMain','CubeBase'])
        assert set(reports)=={p.stem for p in build.glob('*.lean')}
        print('Modules checked',len(reports))
        root='OAI.NumberTheory.Beal.Cyclic.Nine.Simple.'
        claims('HxHeight',[root+'height56'])
        claims('HxMain',[root+x for x in ('thin235','noFull','noScaled')])
        claims('HxCert',['OAI.NumberTheory.Beal.Edwards.Simple.finite2'])
        claims('CubeBase',['CubeBase.simple','CubeBase.scaled','CubeBase.cap'])
        if os.environ.get('FRESH')=='1':
            subprocess.run(['leanchecker','-v','--fresh','CubeBase'],cwd=build,env=env,check=True)
