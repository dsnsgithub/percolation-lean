from exit_cost import poly, root, ball, box
import time
def count(d):
    c = poly(d); return c
for name,d in [('ball3',ball(3)),('box5',box(-2,2,-2,2)),('box4x5',box(-1,2,-2,2)),('box6x5',box(-2,3,-2,2)), ('box6',box(-2,3,-2,3))]:
    t=time.time(); c=poly(d); 
    # number of animals: recount via sum of coefficient keys isn't count; recompute count
    print(name, len(d), 'root', round(root(c),6), 'time', round(time.time()-t,1), flush=True)
