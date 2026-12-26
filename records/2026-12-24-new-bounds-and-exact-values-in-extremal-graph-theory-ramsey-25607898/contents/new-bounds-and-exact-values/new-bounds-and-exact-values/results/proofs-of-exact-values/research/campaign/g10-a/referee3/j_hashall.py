"""Check 4b: CNF hash of all 840 roots."""
import sys,json,hashlib,subprocess; from ref_u import *; sys.path.insert(0,TH); import local
z=json.load(open(GA+'/combo_23_32/roots_840.json')); U=ubounds(known([tuple(x) for x in z['key'][1]]),23,32); U.pop((23,32)); c=local.Cell(23,32,76,U); LA={int(k):v for k,v in json.load(open('live_after.json')).items()}
g=sum(hashlib.sha256(subprocess.run([HERE+'/enc3'],input=c.spec(r['config'],LA[r['after']]).encode(),capture_output=True,check=True).stdout).hexdigest()==r['cnf_sha'] for r in z['sat']); print('all roots: hashes equal',g,'of',len(z['sat']),'DONE')
