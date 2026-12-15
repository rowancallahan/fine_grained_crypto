import subprocess,resource,sys,time
t=time.time()
p=subprocess.run(sys.argv[1:],capture_output=True,text=True)
print(p.stdout[-2000:],p.stderr[-1000:])
print('time',round(time.time()-t,1),'maxrss MB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss//1024)
