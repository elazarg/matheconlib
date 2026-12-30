# How a colimit can lose a coordination device

[The shrinking-interval game](VanishingSignals.md) · [The square](#the-square-in-the-example) · [The general test](#finding-a-vanishing-signal) · [The game colimit](#why-the-legs-of-a-game-colimit-matter) · [Borel strategies](#what-changes-if-responses-need-only-be-measurable)

A player’s response is a map **out of** an observation space. Write $F:J\to\mathbf{Met}$ for the signal diagram with nonexpansive arrows, and $U:\mathbf{Met}\to\mathbf{Top}$ for the forgetful functor. Suppose both colimits exist. Write

$$
K=\operatorname{colim}(UF),\qquad X=U(\operatorname{colim}F).
$$

Let $t_i$ and $m_i$ denote their legs in $\mathbf{Top}$. The [comparison](../MathEconLib/VanishingSignals/ObservationComparison.lean#L32) $q:K\to X$ is the unique continuous map with $qt_i=m_i$. Given continuous responses $s_i:F_i\to A$ satisfying $s_j F(f)=s_i$ for each $f:i\to j$, there is exactly one continuous $s:K\to A$ with $st_i=s_i$. This is the familiar formula

$$
\mathbf{Top}(K,A)\simeq\lim_{i\in J^{\mathrm{op}}}\mathbf{Top}(UF_i,A).
$$

For an interval of actions Lean constructs this [bijection of response plans](../MathEconLib/VanishingSignals/VanishingPair.lean#L81). The physical question is whether $s=gq$ for some continuous $g:X\to A$.

## The square in the example

Include the [used signals](VanishingSignals.md#what-about-deviations) into the full space of sender choices at every scale. This gives the horizontal maps below. The square commutes by [naturality](../MathEconLib/VanishingSignals/ObservationComparison.lean#L47).

$$
\begin{array}{ccc}
[0,1] & \xrightarrow{\quad r\mapsto(0,r)\quad} & K\\
\downarrow && \downarrow q\\
\{\ast\} & \xrightarrow{\qquad\ast\mapsto 0\qquad} & [0,1]
\end{array}
\qquad
K=(\{0\}\times[0,1])\cup([0,1]\times\{1\}).
$$

It is **both a pullback and a pushout** in $\mathbf{Top}$.

* The [pullback](../MathEconLib/VanishingSignals/VanishingFiber.lean#L79) says the used observation colimit is exactly the fiber over the used physical colimit. A map into $K$ over zero has the unique lift given by its second coordinate.
* The [pushout](../MathEconLib/VanishingSignals/VanishingFiber.lean#L103) says identifying that fiber to a point accounts for the entire loss. For a plan $s$ constant on the fiber, the unique descended plan is $g(x)=s(x,1)$. This is continuous, and $gq=s$ on both arms.

Applying $\mathbf{Top}(-,A)$ turns the pushout into a [pullback of plans](../MathEconLib/VanishingSignals/VanishingFiber.lean#L124). Concretely a physical plan is a plan on $K$ together with a single response at zero agreeing with its restriction to the vertical arm. The decoder $(x,r)\mapsto r$ restricts to the identity on that arm. This is the obstruction, including all unused sender actions.

The same pushout [tests equilibrium laws](../MathEconLib/VanishingSignals/MatchingPushout.lean#L50). Fix any continuous plan $s:K\to[0,1]$ and have both followers play $s$ in the game with common payoff $-(a-b)^2$. For every sender lottery $\rho$ the resulting law $(q,s,s)_*\rho$ is achievable with the observation $K$. The following are equivalent.

* For each $\rho$, some physical sequential equilibrium realizes that law. Players may change their strategies with $\rho$.
* One continuous physical plan realizes the laws for all $\rho$, using the physical sender lotteries $q_*\rho$.
* The restriction $r\mapsto s(0,r)$ is constant.

The pushout supplies the [single physical plan](../MathEconLib/VanishingSignals/MatchingPushout.lean#L77) from the last condition. The second implies the first. If the last condition fails, pick two points of the vertical arm where the plan differs and mix them equally. Their physical observation is fixed. Independence there rules out the resulting nonconstant diagonal, proving the converse.

## General diagrams

The legs of a metric colimit are [jointly surjective](../MathEconLib/ForMathlib/Topology/MetricSpace/FilteredColimit.lean#L32). Otherwise their union, with the subspace metric, would itself receive the cocone. The induced map from the colimit into this union followed by inclusion would have to be the identity. Hence $q$ is onto. If $K$ is compact, $q$ is a quotient map and therefore the [coequalizer](../MathEconLib/VanishingSignals/ObservationComparison.lean#L113) of the two projections

$$
K\times_X K\rightrightarrows K \xrightarrow{q} X.
$$

Consequently a continuous response descends exactly when it takes the same value on each such pair. In this case $U$ preserves the colimit [precisely when $q$ is injective](../MathEconLib/VanishingSignals/ObservationComparison.lean#L119).

### Finding a vanishing signal

Suppose now that $J$ is filtered and $K$ is compact Hausdorff. The following are [equivalent](../MathEconLib/VanishingSignals/VanishingPair.lean#L165).

1. $U$ fails to preserve this colimit.
2. At some stage $i$ there are two signals $a,b$ and a compatible family of continuous interval-valued responses with $s_i(a)=0$ and $s_i(b)=1$, yet for every $\varepsilon>0$ some $f:i\to j$ gives $d_j(F(f)a,F(f)b)<\varepsilon$.

After such an arrow, further transports keep the distance below $\varepsilon$ while the two outputs stay at zero and one. The arrows may merge some points and miss others.

The key is the [distance formula](../MathEconLib/ForMathlib/Topology/MetricSpace/FilteredColimit.lean#L146)

$$
d_X(m_i a,m_i b)=\inf_{f:i\to j}d_j(F(f)a,F(f)b).
$$

The left side is a lower bound by nonexpansiveness. For the converse fix $a$ and, for $y\in F_k$, put

$$
h_k(y)=\inf_{f:i\to j,\;g:k\to j}d_j(F(f)a,F(g)y).
$$

These functions are nonexpansive and compatible. Restricting to common stages reached through a specified arrow from $k$ leaves the infimum unchanged, since filteredness completes every span to a commuting square. They induce a nonexpansive $h:X\to\mathbb R$ with $h(m_i a)=0$. In $h_i(b)$ the arrows $f,g$ can be made equal by postcomposing both with a further arrow. Thus $h(m_i b)$ equals the right side, which gives the reverse inequality.

If preservation fails, choose two distinct points of $K$ over one point of $X$. They have representatives at a common stage by filteredness. Separate the points by a continuous $K\to[0,1]$ and use the distance formula. Conversely, any such pair remains distinct in $K$ by the responses, and has equal image in $X$ by the same formula.

### Which responses survive?

A compatible family into **any metric action space** has a uniformly continuous physical implementation precisely when [one modulus works across all stages](../MathEconLib/ForMathlib/Topology/MetricSpace/FilteredColimit.lean#L206). This statement needs only filteredness and the metric colimit. For each $\varepsilon>0$ take $\delta>0$ that works at every stage. If two physical signals are closer than $\delta$, represent them by stage signals. The distance formula brings these representatives to a common stage at distance less than $\delta$. The responses there differ by less than $\varepsilon$. In particular they agree on representatives of the same point. This defines a response on the physical colimit with the same modulus. The converse follows by nonexpansiveness of its legs. When $X$ is compact this also characterizes continuous implementation.

For a compact Hausdorff $K$ and an interval-valued decoder, there are [three equivalent tests](../MathEconLib/VanishingSignals/PairEquilibrium.lean#L136). Check the modulus on the stages, check equality on the fibers of $q$, or run the game below on every fair two-point lottery.

### The equilibrium consequence

Suppose $K$ is compact Hausdorff and separable, with its Borel events. Compare two games with common payoff $-(a-b)^2$. In the first the sender chooses a label in $K$, the followers see it, and the physical report is $q$. In the second the sender chooses a point of $X$ and the followers see just that point. [Equality of their sequential equilibrium laws is equivalent to preservation](../MathEconLib/VanishingSignals/PairEquilibrium.lean#L161) for **any** diagram shape.

Indeed, if preservation fails, take two distinct labels in one fiber. A continuous interval-valued function sends them to zero and one respectively. The sender mixes them equally and the followers match at the function value after every choice. Everyone earns the maximum zero. This yields a fair common bit over a fixed physical point, beyond the reach of independent private randomization there. In the other direction $q$ is a homeomorphism. [Reindexing observations](../MathEconLib/VanishingSignals/PairEquilibrium.lean#L81) then preserves every public game’s sequential outcome laws in this class at every tolerance.

For filtered diagrams, [a test with only the stages and metric cocone](../MathEconLib/VanishingSignals/StageOutcomes.lean#L142) works even without assuming $K$ separable. For every compatible decoder, every stage and every fair lottery on two signals there, is the joint law of the metric image and both responses a physical sequential equilibrium law? Failure is witnessed by a vanishing pair at one stage. Push its lottery forward along any arrow. Compatibility of responses and metric legs [keeps that law unchanged](../MathEconLib/VanishingSignals/StageOutcomes.lean#L57). At compact metric stages the decoder gives an [exact sequential profile](../MathEconLib/VanishingSignals/PairEquilibrium.lean#L50).

### Where a weak limit enters

To compare original physical coordinates we need a way to report them in one space. Fix a stage $i$ and a lottery $\rho$ there. Take any net of arrows $f_\lambda:i\to j_\lambda$ and continuous evaluations $e_\lambda:F_{j_\lambda}\to X$. Assume

$$
e_\lambda F(f_\lambda)\longrightarrow m_i
\quad\text{uniformly on }F_i.
$$

Use the transported lottery and the prescribed decoder at each target. Their joint laws in physical coordinates are

$$
\big(e_\lambda F(f_\lambda),s_i,s_i\big)_*\rho
\ \longrightarrow\
(m_i,s_i,s_i)_*\rho.
$$

The equality uses compatibility. [Convergence is weak](../MathEconLib/VanishingSignals/StageOutcomes.lean#L76) by uniform continuity of continuous tests on the compact outcome space. For a vanishing pair at compact metric stages this exhibits a net of actual equilibrium laws whose limit is ruled out by physical observations alone. The hypothesis concerns the physical coordinates, which the abstract diagram by itself does not specify.

The [comparison of equilibria](VanishingSignals.md#how-general-is-the-answer) further identifies **all** limits of compatible profiles for compact rescalings with converging physical evaluations.

## Why the legs of a game colimit matter

In the [category of public games](VanishingSignals.md#does-forming-equilibria-commute-with-a-colimit-of-games) an arrow preserves incentive bounds. It may change the reported physical signal. That freedom is useful because the physical signals actually change with scale. It also means that identifying the game at the tip of a colimit only up to game isomorphism cannot by itself specify a physical limit.

Consider [a diagram of public games](../MathEconLib/VanishingSignals/GameRescaling.lean#L87) in which changes of scale never increase deviation losses. Use labels $K$, charts $h_i$, physical evaluations $e_i$ and uniform limit $e_i h_i\to q$. Write $L$ for the game colimit with observations $K$, and $\ell_i$ for its legs. A second cocone $c_i:G_i\to B$ induces a unique game arrow $d:L\to B$. Write $p_B$ for the physical report in $B$, and $d_+$ for the forward map on choices. We [require](../MathEconLib/VanishingSignals/GameReports.lean#L126) that for each $z\in K$ and any $i$,

$$
e_j(h_j z)\ \longrightarrow\ p_B\big((c_i)_+(h_i z)\big)\qquad (j\to\infty).
$$

The right side is independent of $i$ since $c_i=d\ell_i$ and $(\ell_i)_+h_i=\mathrm{id}$. Uniqueness of limits makes the condition equivalent to $p_Bd_+=q$. Thus among cocones reporting the limiting action, the [unique universal arrow](../MathEconLib/VanishingSignals/GameReports.lean#L156) automatically preserves the physical coordinate. It also [preserves joint laws](../MathEconLib/VanishingSignals/GameReports.lean#L41). The pushed lottery uses $d_+$ and the pulled response uses a left inverse, so on each realized signal those two changes cancel.

In the full costless example $K$ is homeomorphic to the interval. Any homeomorphism $b:K\to[0,1]$ renames observations and gives an isomorphism of games to the physical game, since the payoffs ignore the signal. Postcompose the colimit legs with it and the physical game becomes the vertex of a [colimiting cocone](../MathEconLib/VanishingSignals/GameComparison.lean#L52). The new legs report $b(z)$, which cannot agree everywhere with $q(z)$ since $q$ identifies the entire vertical arm. No game arrow to the physical game can do so, since every forward map has a left inverse. In particular transporting the decoder by any such renaming [changes its limiting joint law](../MathEconLib/VanishingSignals/GameComparison.lean#L101).

The [arrow in the other direction](../MathEconLib/VanishingSignals/GameComparison.lean#L69) preserves the report. Send $x$ to $(x,1)$ and read every $(x,r)$ as $x$. This realizes every physical equilibrium law in the game with labels, and the uniform diagonal proves [strict inclusion](../MathEconLib/VanishingSignals/GameComparison.lean#L108).

The condition is **necessary as well as sufficient** for the costless game. For any game cocone the following are equivalent.

1. The cocone reports the physical limits of all signals.
2. Its universal arrow from $L$ [preserves each exact equilibrium's joint law](../MathEconLib/VanishingSignals/ReportedEquilibria.lean#L51).
3. For each exact equilibrium on $L$, put that profile back in the coordinates of every stage. The resulting joint laws [converge weakly](../MathEconLib/VanishingSignals/ReportedEquilibria.lean#L87) to the law obtained by the universal arrow.

For the converse in (2), choose any one label $z$ with certainty and match constantly at zero. This is an exact sequential equilibrium. Its physical marginal is the point mass at $q(z)$, so equality of joint laws forces the report at $z$. Equivalence with (3) follows from the canonical weak convergence result and uniqueness of the weak limit. If the second cocone is also colimiting, the universal arrow is invertible. Its image exhausts its apex equilibria. Hence all colimiting cocones reporting the physical limits give [the same set of realized laws](../MathEconLib/VanishingSignals/ReportedEquilibria.lean#L100).

Equivalently, condition (3) can quantify directly over compatible families of finite-stage equilibria. In categorical language these are the [sections of the diagram](../MathEconLib/VanishingSignals/ReportedEquilibria.lean#L139) $i\mapsto E(G_i)$ of equilibrium sets. Every such family gives one class in its colimit, by sending any component along a leg. Conversely, in this costless example one can recover every component of the family from that class because each change of scale is an isomorphism. The [criterion on compatible families](../MathEconLib/VanishingSignals/ReportedEquilibria.lean#L155) says the cocone reports limiting physical actions precisely when evaluating each such class gives the weak limit along its family.

## What changes if responses need only be measurable?

Suppose there are countably many stages, each compact metric. Assume the Top colimit $K$ is Hausdorff and the metric colimit $X$ is compact. The following are [equivalent](../MathEconLib/VanishingSignals/BorelComparison.lean#L178), **even when $K$ is noncompact**.

1. The functor $\mathbf{Met}\to\mathbf{Meas}$ sending a metric space to its Borel events preserves this colimit.
2. The continuous comparison $q:K\to X$ is injective.
3. The two games with quadratic matching have the same sequential equilibrium laws when players use Borel strategies.

The [key fact](../MathEconLib/ForMathlib/MeasureTheory/CompactCover.lean#L27) concerns a Hausdorff space $Y$ covered by countably many continuous images of compact metric spaces. A map from $Y$ is measurable if its composites with the covering maps are measurable. Each image is closed. On each image a Borel section of the covering map recovers the restriction of the proposed map. Countably many such restrictions suffice. In particular $K$ with its Borel events is [the Meas colimit](../MathEconLib/VanishingSignals/BorelComparison.lean#L65). The stages also give $K$ a countable dense set by taking the images of countable dense sets.

If $q$ is injective, it is bijective. Test measurability of $q^{-1}$ on the metric legs $m_i$ by the same covering argument. There $q^{-1}m_i=t_i$ is continuous. So $q$ is an isomorphism in Meas, which is [precisely condition (1)](../MathEconLib/VanishingSignals/BorelComparison.lean#L130). Reindexing the game by this Borel isomorphism preserves [all sequential laws](../MathEconLib/VanishingSignals/BorelComparison.lean#L158) in this class of public games. A collision is detected by a fair lottery on its two labels as before. A Borel test of a singleton suffices to tell them apart.

The distinction is visible [even with finite stages](../MathEconLib/VanishingSignals/FiniteSignals.lean#L139). Let $X$ be an infinite countable compact metric space, for instance $\{0\}\cup\{1/n:n\ge1\}$. Take all finite subsets ordered by inclusion, with their inherited distances. This is a filtered diagram of isometric embeddings. [Top gives the discrete space](../MathEconLib/VanishingSignals/FiniteSignals.lean#L65) on $X$ since every function on it is continuous on the finite subsets. [Met gives the original metric](../MathEconLib/VanishingSignals/FiniteSignals.lean#L97) on $X$ since every pair is already together in a finite subset. The comparison is a continuous bijection, and the inverse cannot be continuous since an infinite discrete space is not compact. Both Borel structures are the full power set.

Thus the Top comparison can fail with no hidden random bit. An event can remain measurable while its indicator loses continuity. In the shrinking-interval game all ranks have the same physical image. Even Borel strategies cannot reproduce the nonconstant diagonal at that point.
