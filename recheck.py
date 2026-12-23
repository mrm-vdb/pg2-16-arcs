"""Rebuild the project in an isolated directory and check axioms. No downloads."""
from pathlib import Path
import tempfile,subprocess,os,time,shutil
root=Path(__file__).resolve().parent
lean=os.environ.get('LEAN', 'lean')
start=time.monotonic()
print(subprocess.check_output([lean,'--version'],text=True).strip())
with tempfile.TemporaryDirectory(prefix='pg216-') as lib:
    env=dict(os.environ,LEAN_PATH=lib)
    audited={'Plane':'PlaneBound.arc_length_le_146',
             'Projective':'PlaneBound.arc_length_le_146_of_linear_system',
             'Upper':'Model16.upper146', 'Lower':'Model16.example146_max',
             'Maximum':'Model16.maximum_146'}
    for name in ['Algebra','Count','Factors','Incidence','Reduction','Plane',
                 'Frames','ShiftProduct','Reciprocal','LinearSystem','BasisBuild',
                 'ChartBuild','CoordinateProof','Projective','Field16','Concrete',
                 'Upper','Lower','Maximum']:
        t=time.monotonic()
        shutil.copyfile(root/(name+'.lean'), Path(lib)/(name+'.lean'))
        p=subprocess.run([lean,'-j4','-o',str(Path(lib)/(name+'.olean')),name+'.lean'],
                         env=env,cwd=lib,capture_output=True,encoding="utf-8",errors="replace",timeout=180)
        out=p.stdout+p.stderr
        if p.returncode or 'sorry' in out or 'error:' in out or 'warning:' in out:
            print(out[:1300])
            raise SystemExit(1)
        if name in audited:
            lines=[s for s in out.splitlines() if ("'"+audited[name]+"' depends on axioms") in s]
            if len(lines)!=1 or not lines[0].endswith('[propext, Classical.choice, Quot.sound]'):
                raise SystemExit("Unexpected dependency report")
            print(lines[0])
        print(name,round(time.monotonic()-t,2),'s')
print('Clean build of the concrete maximum theorem in',round(time.monotonic()-start,2),'s')


