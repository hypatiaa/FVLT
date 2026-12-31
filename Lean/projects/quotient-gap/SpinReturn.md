# Noncommuting turns and the return to a product address

[Lean](SpinReturn.lean) · [Replay](SpinReturn.log) · [Integer census](return120.py) · [First rotor](SpinOrbit.md)

Take the Farey step from mirrors at 0/1 and 1/6, giving 1/3 turn. Conjugate its rotor by i to change the axis. The two unit quaternions are (1+i+j+k)/2 and (1+i−j−k)/2. Their spatial actions R and S send (x,y,z) to (z,x,y) and (−z,−x,y). They genuinely fail to commute.

## Exact return theorem

Use the turn p/(2n²) and write t=πp/n². The phase vector has coordinates sin t, (−sin t−√3 cos t)/2 and (−sin t+√3 cos t)/2. Their sum is zero. R adds exactly 1/3 turn and four times their product equals −sin(3t).

For n² < p < 3n² with p a unit modulo six, no coordinate vanishes. Otherwise n² divides 3p. If three divides n this contradicts the unit condition. Otherwise n² divides p, leaving only the impossible even product 2n².

Every finite word in R and S produces a cyclic permutation followed by zero or two sign changes. Two sign changes return to the original plane only when the unchanged coordinate vanishes. Hence **every return of an admissible product is already available using R alone**. This includes paths that leave the plane for many steps. Both inverses are positive words since each rotation has order three. The proof is uniform for these generators and this phase chart.

The identity and RSR, RRS, SRR sum to zero on every input vector. This reuses the same input four times. The three nonidentity outputs are off the phase plane for admissible inputs. Such averaging cannot pay for four distinct arithmetic terms.

## A separate bound for any single tilted rotation

In coordinates on a fixed phase plane, the condition for a rotated vector to lie in that plane is a linear equation ax+by=0. When its coefficients are not both zero, two solutions have zero determinant (twoReturns). Thus a circle centered at the origin in the plane has at most two returning directions. In the open product interval of length 2n² every turn has at most one product representative. This geometric application uses elementary linearity and the circle intersection argument.

For any two products and any ordered weights bounded by two, twoCost proves the absolute sum restricted to their union is at most 4 times the site count. Each positive first factor has at most one partner per product. The second fiber excludes the first. In the band n<a≤√3 n there are at most n sites. This bounds a small exceptional contribution, without assigning matching credit or assuming disjoint endpoints across different products. A growing collection of tilts cannot spend this bound repeatedly for free.

## Worked lattice

The exact Python census closes the signed permutation group at 12 actions, three preserving the original plane. It independently groups products by the available third turns. V consists of squarefree sites coprime to six in the band. The final column sums the ordered Möbius products with the original strip bonus.

|n|products|singletons|pairs|triples|W|
|---:|---:|---:|---:|---:|---:|
|899|20077|20077|0|0|240|
|900|20077|18742|660|5|254|
|901|20091|20091|0|0|352|
|1800|79128|73866|2598|22|104|

Grouping spends no matching capacity. In particular the disjoint triple of scalar mass −6 at 1800 has no extra planar partner under these words. The counts are computational. Lean checks the universal return theorem and the separate two-product inequality. No principal window, original cancellation bound, RH or GRH enters. Controlling the remaining signed sum uniformly is open.
