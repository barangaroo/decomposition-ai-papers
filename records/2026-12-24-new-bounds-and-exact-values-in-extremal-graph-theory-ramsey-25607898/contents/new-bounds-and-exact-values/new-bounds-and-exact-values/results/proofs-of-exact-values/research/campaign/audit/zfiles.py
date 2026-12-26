import sys,json,subprocess,re,html
for i in sys.argv[1:]:
    d=json.loads(subprocess.run(['curl','-s','https://zenodo.org/api/records/'+i],capture_output=True,text=True).stdout)
    m=d['metadata']; print('=====',i,d['created'][:10],m['title']); print(re.sub('<[^>]+>',' ',html.unescape(m.get('description','')))[:1500]); print('FILES',[(f['key'],f['size']) for f in d['files']][:30])
