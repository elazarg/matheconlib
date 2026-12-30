# When a public signal vanishes, what happens to coordination?

**The same shrinking intervals have an interval as their colimit in Top and a point in Met** with nonexpansive maps. The common signal survives in the first and disappears in the second. That difference changes which joint laws can arise in sequential equilibrium.

A strategy responds to an observation, so it is a map **out of** the observation space. Compatible continuous responses at all scales give a single response on the Top colimit. Can the players still follow it using only the physical signal? Exactly when the response factors through the canonical map from the Top colimit to the underlying space of the Met colimit. The decoder in this example fails that test.

[Concrete Lean theorem](../MathEconLib/VanishingSignals/SequentialEntanglement.lean#L88) · [Colimits of games](#does-forming-equilibria-commute-with-a-colimit-of-games) · [Categorical proofs](ObservationColimits.md) · [Tests](../MathEconLibTest/VanishingSignals.lean)

## A continuous game

A sender chooses $x\in[0,1]$. Two followers see $x$, choose $a,b\in[0,1]$ simultaneously, and randomize independently given $x$. All three players get $-(a-b)^2$. Actions range over compact intervals and payoffs are continuous. Strategies may be Borel measurable.

Take $U$ uniform on the unit interval. For $n=1,2,\ldots$ the sender plays $U/n$. After **every** choice $x$, each follower plays $s_n(x)=\min(nx,1)$. Everyone earns the maximum zero. The plans are continuous and pass the sequential test, including after unused moves. Along the same draw,

$$
(X_n,A_n,B_n)=(U/n,U,U)\longrightarrow (0,U,U).
$$

At the physical limit, conditioning on $0$ leaves a product of two private lotteries. Independent draws that agree almost surely must be constant. So even allowing different strategies, this game with only the physical observation cannot produce the limiting law. Observing the rank $U$ as well makes it an exact equilibrium outcome. This is the sense of *strategic entanglement* here. For the terminology and related games, see [Myerson and Reny, pp. 18–20](https://home.uchicago.edu/rmyerson/research/bigseqm.pdf#page=18). The quadratic game isolates the observation issue.

## The same arrows in different categories

On the used signals $Y_n=[0,1/n]$, put $f_{nm}(x)=nx/m$ for $n\le m$. The decoders form a cocone, since $s_m f_{nm}=s_n$. In particular $u/n$ and $u/m$ represent the same label $u$.

| Category | Allowed maps | Colimit | Image of $x\in Y_n$ |
|---|---|---|---|
| Set | Functions | Unit interval | $nx$ |
| Top | Continuous | Usual unit interval | $nx$ |
| Meas | Measurable | Borel unit interval | $nx$ |
| PMet | Nonexpansive | Unit interval, all distances zero | $nx$ |
| Met | Nonexpansive | One point | $\ast$ |
| MeasPMet | Measurable and nonexpansive | Zero distances with the original Borel events | $nx$ |

In the first three rows every arrow is invertible. For a nonexpansive cocone the images of $u$ and $v$ are at distance at most $|u-v|/n$ for **every** $n$. That forces zero distance. A metric target therefore identifies the two images. A pseudometric target can keep them distinct.

The canonical map from the Top colimit into the underlying space of the Met colimit is the constant map $[0,1]\to\{\ast\}$. Thus **forgetting the metric fails to preserve this colimit**. Each decoder is continuous. Its slope on the used interval is $n$. The game permits them. A common modulus of continuity across scales would force them to agree on collapsed fibers.

The Borel sets of the zero pseudometric are just the empty set and the whole space. To use the rank measurably one can retain its Borel events separately, as in the last row. See [the five universal properties](../MathEconLib/VanishingSignals/ShrinkingInterval.lean#L142) and [the measurable comparison](../MathEconLib/VanishingSignals/RankInformation.lean#L25).

## What about deviations?

The sender can choose the whole interval at every scale. For $n\ge2$ use the graph

$$
K=(\{0\}\times[0,1])\cup([0,1]\times\{1\}),\qquad
h_n(x,r)=(1-1/n)x+r/n.
$$

Each $h_n$ is a homeomorphism onto the action interval and $s_n(h_n(x,r))=r$. The arrows $h_m h_n^{-1}$ preserve the pair $(x,r)$. They stretch the horizontal arm in physical units. To make the arrows nonexpansive we divide the stage distance by $1-1/n$, giving that arm length one. The distance between labels is then $|x-y|+|r-t|/(n-1)$, decreasing to $|x-y|$. The actual action used in payoffs stays within $1/n$ of $x$ on both arms.

| Choice set | Top colimit | Met colimit | Comparison |
|---|---|---|---|
| Used signals | $[0,1]$ | A point | $r\mapsto\ast$ |
| All signals | $K$ | $[0,1]$ | $(x,r)\mapsto x$ |

The first row sits inside the second by $r\mapsto(0,r)$ and $\ast\mapsto0$. This [commuting square](ObservationColimits.md#the-square-in-the-example) is both a **pullback** and a **pushout**. The missing interval is precisely the fiber over zero. Collapsing it gives the entire physical space. A plan on $K$ passes to the physical space exactly when it gives a single answer on that fiber.

The [decoder equilibrium](../MathEconLib/VanishingSignals/DecoderEquilibrium.lean#L114) transports the sender lottery and both complete response plans to one profile on $K$. Its lottery is the law of $(0,U)$ and its plan at $(x,r)$ is to match at $r$. Even allowing different physical strategies for each sender lottery leads to the [same test on the fiber](../MathEconLib/VanishingSignals/MatchingPushout.lean#L50).

## How general is the answer?

For compact metric labels $K$, consider a directed family of homeomorphic copies whose distances decrease to the distances pulled back along a surjection $q:K\to X$. Here $X$ is compact metric. Physical evaluations converge uniformly to $q$ in label coordinates. A compatible family pushes the sender lottery along the arrows and pulls the response plan back along them. The following are equivalent.

1. The functor $\mathbf{Met}\to\mathbf{Top}$ preserves this colimit.
2. $q$ is injective.
3. The weak limits of **compatible exact** sequential equilibrium outcomes in the matching game are exactly the equilibrium outcomes with only $X$ observed.
4. For every public sender game with continuous payoffs and finitely many simultaneous followers with compact metric action spaces, the analogous equality holds for compatible profiles with regret tending uniformly to zero.

If $q(a)=q(b)$ for $a\ne b$, choose $a$ or $b$ with probability $1/2$. The followers can match at $d(z,a)/(d(z,a)+d(z,b))$ after any label $z$. This yields a fair common bit over one fixed physical signal. In the other direction $q$ is a homeomorphism, so all plans can be read on $X$. See [the equivalences](../MathEconLib/VanishingSignals/EquilibriumComparison.lean#L65), [the passage to the limit](../MathEconLib/VanishingSignals/SequentialLimits.lean#L105) and [the modulus criterion](../MathEconLib/VanishingSignals/SequentialPreservation.lean#L77).

For general filtered diagrams the arrows can even identify points. With compact Hausdorff Top colimit, failure of preservation is equivalent to a [two-signal test](ObservationColimits.md#finding-a-vanishing-signal). Two signals at one stage can be brought arbitrarily close by later arrows while a compatible continuous response keeps separating them. A fair lottery on that pair suffices to witness the loss of coordination. [Weak convergence](ObservationColimits.md#where-a-weak-limit-enters) additionally uses the physical coordinates of the stages.

**Borel strategies can survive a loss of topology.** With countably many compact metric stages, a Hausdorff Top colimit and a compact metric colimit, the exact test for equality of matching laws is preservation by $\mathbf{Met}\to\mathbf{Meas}$. [Finite subsets of a convergent sequence](ObservationColimits.md#what-changes-if-responses-need-only-be-measurable) give different topologies with identical Borel events. For the shrinking intervals every rank maps to the same point, so both tests detect a loss.

## What if the players change the encoding?

The arrows matter even when all stages describe the same game. Here are three answers for the very same costless game. In each row the desired law is $(x,U,U)$.

| Information and strategies | Possible values of $x$ |
|---|---|
| Only the physical observation in the limiting game | None |
| Weak limits of exact profiles compatible with the chosen arrows | Only $0$ |
| Weak limits of exact profiles freely chosen at each scale, with continuous responses | Every $x\in[0,1]$ |

The middle row follows because only the fiber over zero contains more than one label. More generally, in this matching game with standard Borel observations, [a uniform diagonal at $x$ is possible exactly when its fiber is uncountable](../MathEconLib/VanishingSignals/FiberSize.lean#L101). For a discrete rank each positive atom needs a distinct label.

For the last row send $(1-w)x+wU$ with $w=1/n$ and recover $U$ by subtracting $(1-w)x$, dividing by $w$ and clipping to $[0,1]$. This also works at both endpoints. [Lean checks these continuous plans](../MathEconLib/VanishingSignals/MovingInterval.lean#L105), including deviations beyond the moving interval.

## Does forming equilibria commute with a colimit of games?

**For the costless game and the specified game arrows, yes.** A [game arrow](../MathEconLib/VanishingSignals/PublicGame.lean#L63) sends observations forward and reads them back by a measurable left inverse. It preserves feasibility and bounds the loss at every target deviation by the loss at its readout, for every profile. Thus it transports a sender lottery forward and a response plan by composition with the readout. The quotient identifying different labels has no such left inverse. The result therefore makes no assertion of commutation for arbitrary categories of games.

Changes of scale rename observations and leave all losses unchanged. The [game colimit](../MathEconLib/VanishingSignals/FreeColimit.lean#L75) retains $K$, and the exact equilibrium functor preserves it.

**Which game colimits give the correct physical predictions?** In this costless example, a game cocone gives the weak limit of every compatible family of exact equilibria precisely when its legs report the limiting physical choices. [Lean proves both directions](../MathEconLib/VanishingSignals/ReportedEquilibria.lean#L155). To see why the legs matter, $K$ is homeomorphic to an interval. Renaming its points can make the physical game itself the vertex of a colimiting cocone. That renaming sends different ranks to different points, while their actual physical choices all tend to zero. [The resulting joint laws differ](ObservationColimits.md#why-the-legs-of-a-game-colimit-matter).

**A positive price separates the two orders of taking limits.** On the used intervals charge the sender $\kappa x$ with $\kappa>0$. At every finite scale exact play requires $x=0$. In the observation game every rank costs zero. For a rank lottery $R$ at scale $n$, sender regret is $\kappa\mathbb E[R]/n$. Thus the uniform diagonal is attainable at every fixed positive tolerance eventually, and absent from the colimit of the exact outcomes. [The functor calculation](../MathEconLib/VanishingSignals/PriceInterchange.lean#L117) and [the outcome calculation](../MathEconLib/VanishingSignals/PriceOutcomes.lean#L114) use the price alone for the sender. [The full interval result](../MathEconLib/VanishingSignals/FullEquilibria.lean#L131) also includes the sender's mismatch loss.

## Scope and verification

This is a public-move definition of sequential equilibrium for the game above. The [sequential test](../MathEconLib/VanishingSignals/PublicSequential.lean#L66) allows every mixed sender deviation and every unilateral mixed deviation by a follower at every observation. [Consistency](../MathEconLib/VanishingSignals/PublicConsistency.lean#L40) uses one sequence of full-support behavioral perturbations approximating behavior and conditional laws uniformly in variation. For this public simultaneous continuation it is equivalent to using the product forecast at every observation. Other extensive forms, information structures and choices of arrows require their own arguments.

Lean starts counting at zero. Stage $j$ in the used diagram has width $1/(j+1)$ and in the full diagram has physical width $1/(j+2)$. The inclusion compares the used interval of width $1/(j+1)$ with the first arm of that same length in the rescaled units of the full diagram.

From the repository root, with the pinned Lean toolchain and dependencies available, run

```bash
lake build MathEconLibTest.VanishingSignals
```

The tests import [the entry module](../MathEconLib/VanishingSignals.lean). To inspect a theorem in Lean, use

```lean
import MathEconLib.VanishingSignals

open MathEconLib.VanishingSignals

#check ShrinkingInterval.sequential_entanglement
#print axioms ShrinkingInterval.sequential_entanglement
#check Rescaling.Realization.preserves_iff_exact_matching
#check Observation.preserves_meas_iff_sequential
#check FullInterval.used_pushout
#check FullInterval.equilibrium_colimit
#check FullInterval.reports_iff_compatible
```
