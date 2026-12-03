import sys, subprocess, resource, time, os
f=os.path.realpath(sys.argv[1])
env=dict(os.environ); env['PATH']=os.path.expanduser('~/.elan/bin')+':'+env['PATH']
t=time.time()
r=subprocess.run(['lake','env','lean','-DmaxErrors=200',f],cwd='/home/user/open-math-agents/.oma/formal-conjectures',env=env,capture_output=True,text=True)
print('EXIT',r.returncode,'SECS',round(time.time()-t,1),'PEAK_MB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss//1024)
print((r.stdout+r.stderr)[:3000])
