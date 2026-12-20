# Uniform equilibrium in finite stochastic games

Suppose the players agree on a way to play without knowing when the game
will end. A player considering a deviation gets to learn the end date.
Can the agreed plan still limit that player's expected gain to ε for
every sufficiently long game? Can the players also name the payoff they
are aiming for **before** anyone specifies how small ε will be?

**Yes, for every finite stochastic game with publicly observed states and
actions.** Yannik Ole Schiffner (2026), [*Uniform equilibrium in finite
stochastic games*, Theorem 1.1][archive], gives an existence proof. This
guide follows the [MathEconLib formalization](../MathEconLib/GameTheory/Stochastic.lean)
and compares its arguments with [Schiffner's Lean supplement][original].
The comparison concerns the two formal proofs. The author's guide describes
differences between the supplement and the manuscript.

The main difficulty is easy to see in a one-player game. A stopped machine
pays 0. Starting it makes it run forever, paying 1 from the following round.
Starting immediately earns (n − 1)/n over n rounds. For n ≥ 2, waiting one
round and then starting costs just 1/n. **Following the advice to wait at
every round costs almost the entire payoff.** A proof that makes today's
decision using only tomorrow's promises must explain what happens when
tomorrow keeps bringing the players back to the same decision.

The [machine example and expanded theorem][test] are in the same Lean file.
The example also gives a stopped machine the fictitious continuation value 2
and a running machine the value 1. Waiting then wins the one-step comparison
strictly. This pinpoints what can go wrong with continuation values.

## The argument in brief

First the proof reduces the problem to one initial state and long finite
horizons. Suppose a state still cannot be solved. Use the difficulty of
delivering a promise there to construct a positive function on payoff
vectors. A one-round inequality forces the function to increase on average
unless play keeps passing around exactly the same promise.

The proof then follows connected regions of possible promises towards
lower values of this function. Topology controls what happens when the
regions split. A group of states where play can keep returning might
block the choice of a lower region. The decisive step is to turn exactly
such a group into a uniform equilibrium payoff, using the rewards earned
within it. This contradicts the assumption that its states are unsolved.

## Reading paths

- [The claim and its quantifiers](#the-claim-and-its-quantifiers) explains
  the model and which deviations the theorem covers.
- [From local guarantees to one plan](#from-local-guarantees-to-one-plan)
  isolates the part that ensures uniformity.
- [Where punishments come from](#where-punishments-come-from) and
  [How a rare alarm can help](#how-a-rare-alarm-can-help) explain why the
  incentives hold against a player who changes their entire strategy.
- [Promises and recurrent play](#promises-and-recurrent-play) leads to
  [Turning prices into play](#turning-prices-into-play), the largest change
  in the port.
- [What a rare exit reveals](#what-a-rare-exit-reveals) and
  [Choosing continuation regions together](#choosing-continuation-regions-together)
  explain how the proof finds the classes where the price argument applies.
- [Why the descent ends](#why-the-descent-ends) closes the contradiction.
  [Comparing the formalizations](#comparing-the-formalizations) gives a
  side-by-side source guide and the limits of the comparison.

## The claim and its quantifiers

### Who sees what?

Let I be the finite set of players and S the finite set of states. At state s,
player i chooses an action from a finite nonempty set A(s,i). Write a for the
whole tuple of actions. The stage reward to i is rᵢ(s,a), and the next state
has distribution P(· given s,a). Rewards can be arbitrary real numbers.
Finiteness gives a common bound B on their absolute values.

At the beginning of date 2, for example, the public information is

    completed rounds    (s₀,a₀), (s₁,a₁)
    current state       s₂

A behavioral strategy σᵢ gives a probability distribution over A(s₂,i) at
this history, and likewise at every other finite history. A profile σ is the
collection of all the players' strategies. The players draw independently
given the public information. Nobody sees another player's current draw
before choosing. They all see the full joint action and successor state
afterward.

In [`History`, `Strategy`, `productLaw` and `Game.stage`][basic] the list
stores the latest completed round first. The current state is a separate
argument. At a fixed history the chance of a specific joint action a and
successor t is

    (∏ᵢ σᵢ(aᵢ given the history and s)) · P(t given s,a).

The port uses [`FinDist.productD`][product] for this product. There is no
additional public lottery.

**Why specify play at a history of probability zero?** Imagine player 1
always chooses Left. The others' instructions after Right can determine
whether player 1 would gain by choosing Right. Holding their strategies
fixed lets them react to the new history. If the transition
from a given state and joint action to t has probability zero, changing
strategies cannot make that particular transition occur. The recursion
keeps both kinds of histories and assigns their probabilities under the
profile actually being evaluated.

### What must hold simultaneously?

Write uₖ for player i's expected reward at date k, starting at s under σ.
The first reward is at date 0. The [two evaluations][abel] are

    gₙ(s,σ)ᵢ = (u₀ + ⋯ + uₙ₋₁) / n
    d(q,s,σ)ᵢ = ∑ over k ≥ 0 of q(1 − q)ᵏ uₖ.

Small positive q means patient play. The weights sum to one. In the machine
example the discounted payoff from starting immediately is 1 − q, since
the first reward is zero.

[`Game.uniform_equilibrium`][existence] gives the following order of choices.

1. Fix a payoff table v with |vᵢ(s)| ≤ B for every state and player.
2. For each ε > 0, choose one profile σ, a positive integer N and a cutoff
   0 < q₀ < 1.
3. From **every** starting state s, for **every** n ≥ N and **every**
   0 < q ≤ q₀, the following inequalities hold for each player i and each
   replacement strategy τᵢ. Use either gₙ or d(q,·,·) as E.

       |E(s,σ)ᵢ − vᵢ(s)| ≤ ε
       E(s,σ with i replaced by τᵢ)ᵢ ≤ E(s,σ)ᵢ + ε

The replacement may use the entire public history, randomize, and depend on
the horizon or discount being tested. The chosen σ has to withstand all of
these choices. Both evaluations use the same σ and v. A different accuracy
may require a different σ. For example, one could test the chosen profile
against a deviation that waits until round n − 1 to act, even though σ
itself was chosen before n.

[`Game.Delivers` and `Game.IsUniformEquilibriumPayoff`][uniform] put the
state quantifier inside the evaluation tests. [`uniform_guarantees`][test]
moves it outside both tests. Only universal quantifiers move. The three
witnesses σ, N and q₀ still come before every test.

The result concerns expected payoffs from each initial state. Its use of
all initial states does not imply equilibrium after every history. The
profile remembers how play began. The theorem also makes no guarantee at
ε = 0 or under restrictions to stationary or bounded-memory strategies.
An expectation of a pathwise liminf is a different evaluation.

### What if the deviation cap is stated relative to the target?

Some formulations ask directly that every deviating payoff be at most
vᵢ(s) + ε. Apply the theorem with accuracy ε/2. The prescribed payoff is
at most vᵢ(s) + ε/2, and the deviation adds at most ε/2. Conversely, a cap
of vᵢ(s) + ε/2 together with delivery of at least vᵢ(s) − ε/2 bounds the
gain by ε. The profile and cutoff stay fixed throughout either calculation.

This accounts for the apparent difference in the
[UniformEquilibrium conjecture][conjecture]. Its state-independent action
menus are the special case A(s,i) = A(i). The specialization adds no action
labels. This matters under public monitoring, where even two labels with
identical effects could send different signals.

## From local guarantees to one plan

The long proof in the middle has a smaller goal. For a single state s and
every e > 0, find a bounded vector w, a profile and a horizon cutoff such
that, throughout the tail,

    prescribed average ≥ wᵢ − e
    every unilateral replacement average ≤ wᵢ + e.

These are [`Game.Anchor` and `Game.Statewise`][basic]. At this point w
can still depend on e. Playing exactly as prescribed counts as a replacement,
so the upper bound also applies to prescribed play.

**Fix the target.** Take eₖ = 1/(k + 1) and corresponding vectors wₖ.
They lie in the compact box [−B,B]ᴵ. A subsequence converges to v(s).
Given a new tolerance e, take one term far enough along this subsequence
that both its tolerance and every coordinate error are below e/2. Its
profile works for the whole tail at tolerance e around v(s). This is
`Game.fixed_target`. Compactness is needed only for payoff vectors.

**Combine the starts.** The initial state can always be recovered from
the public history. `Game.glue` uses it to select the original plan for s,
even if play returns to a state previously visited from another start.
[`Game.continuation_dev`][continuation] replaces player i in that plan
with the deviator's actual strategy. The resulting stream agrees date by
date with the deviation from the combined plan. This comparison covers
histories reached only under the deviation. Take the maximum of the finitely
many cutoffs and 1.

**Include discounts.** Suppose two bounded streams u and w satisfy
avgₙ(u) ≤ avgₙ(w) + e for all n ≥ N. The prefix sums of u − w − e are
nonpositive once n ≥ N. Every shorter prefix is bounded above by C = 2BN.
Summation by parts gives

    disc(q,u) − disc(q,w) − e ≤ qC.

Thus q ≤ min(1, e/(C + 1)) gives a discounted error at most 2e.
Crucially, [`abel`][abel] chooses this cutoff before seeing either stream.
It works against every deviation, even when the opponents' responses make
the resulting stream very different. The extra 1 also handles C = 0.

[`Game.uniform_of_statewise`][uniform] takes e = ε/4, compares both sides
with a constant stream, and halves the discount cutoff to make it strictly
less than one. Each side uses at most 2e. Subtracting gives a gain at most
4e = ε. This is the entire passage from per-state certificates to the
advertised theorem.

## Where punishments come from

A plan may promise to punish a player after a suspicious move. Why should
such a punishment exist before we have proved the equilibrium theorem?

For each i the proof constructs a number mᵢ(s) with two properties. The
order of the choices in [`Game.Cap` and `Game.Floor`][promises] matters.

- **Cap.** The other players can select a behavioral plan in advance that
  holds i to at most mᵢ(s) + e against every response, for all long horizons.
- **Floor.** Against any specified opponents, i can select a response
  obtaining at least mᵢ(s) − e throughout a tail. That response may depend
  on the opponents.

The cap bounds the punished player's continuation payoff.
The proof requires no equilibrium among the punishers after an alarm.
The floor implies that an equilibrium target cannot be below mᵢ(s).

### From discounted values to a horizon-independent punishment

Fix i. In the [discounted one-step problem][discounted], the opponents
minimize over independent mixed actions, and i takes a best pure response.
For γ > 0 the score of a joint move is γ times today's reward plus the
expected next value. Divide the resulting minmax by 1 + γ. This operator
contracts distances by at most 1/(1 + γ), so it has a unique fixed point
vγ. The equivalent normalized discount parameter is q = γ/(1 + γ).

Knowing how to punish at each fixed γ still leaves the horizon problem.
The proof needs to change γ during play while controlling both the change
in γ and the change in vγ. The key regularity result is
[`value_boundedVariation`][variation]. Here is the argument behind it.

1. If a value coordinate satisfied no common nonzero polynomial relation
   with γ, an algebraic construction would give a derivation that fixes
   γ and moves that coordinate at unit speed. Think of a derivation as
   a first-order change obeying the sum and product rules.
2. The minmax inequalities rule out that motion. The argument perturbs
   probability vectors while preserving their total mass and treats ties
   in the best-response conditions. At a state of maximal displacement
   the factor 1 + γ exceeds what the continuation can sustain.
3. Hence every coordinate satisfies a polynomial relation. For almost every
   horizontal level, the number of crossings is bounded by a polynomial
   degree. Integrating that bound over the bounded reward range controls
   total variation. The exceptional levels have measure zero.

The delicate steps live in [`polynomial_of_rigidity`][algebra],
[`rigidity` and `value_polynomial`][variation], and
[`boundedVariation_of_polynomial`][crossings]. No smooth selection of
optimal strategies is assumed.

### A simplification in the port — allow a negative balance

Bounded variation supplies a sequence γ₀, γ₁, … with small total sum and
slow adjacent changes. A public running balance u determines the index
k = max(0, floor(u)). Write z = −1 for the upper guarantee and z = 1 for
the lower one. At a realized joint action a, update

    L = 2B + e
    u′ = u + (z · (rᵢ(s,a) − vγₖ(s)) + e) / L.

The balance can move at most one unit per date. Schiffner's
[`advance` and `refund`][old-tracker] truncate it at zero and explicitly
account for the amount lost to truncation. The port lets u go negative.
The [piecewise linear primitive F][tracker] has slope γₖ on each cell and
satisfies F(u) = γ₀u for u ≤ 0.

The combined quantity P = z · vγₖ(s) + L F(u) has nonnegative expected drift
under the appropriate one-step choice. Why doesn't a large negative balance
spoil the finite-horizon estimate? In [`Control.lower_zero`][punish] the
term L F(u) cancels γ₀Lu exactly when u ≤ 0. For u ≥ 0 the total sum of
the γₖ bounds F. Induction then gives both guarantees with a cutoff
independent of the opposing response. [`punishment`][variation] makes them
available before the equilibrium construction starts.

## How a rare alarm can help

Suppose the prescribed plan triggers an alarm with probability p. Someone
changes their randomization and makes the alarm nearly certain. An estimate
under honest play alone says very little about the cost of that deviation.
The relevant error is the probability **under the deviation** that the alarm
rings **and the wrong person is selected**.

A finite observation tree records who controls each draw. Nature can own a
draw too. A player may change their own draws according to the observations
so far. [`Tree.exists_selector`][detection] gives a single public rule with

    Pr under a deviation by i (alarm and selected player ≠ i)
        ≤ √((number of players − 1) · p).

For five players and p = 0.0001 this is at most 0.02, even if the deviator
makes an alarm certain. It gives no small conditional error guarantee when
an alarm itself is rare.

### How the selector knows whom to name

Start each player's weight at 1. If an observation has zero prescribed
probability, the first such draw on a possible deviating path identifies its
owner. Otherwise, suppose the prescribed chance of a future alarm changes
from p to r after a player's draw. Multiply that player's weight by r/p when
p is positive. At p = 0 every supported child also has zero alarm probability,
so the update leaves the weight alone. At a leaf select a player of maximal
weight, with a fixed choice in ties.

[Schiffner's proof][old-detection] tracks products of likelihood ratios
over groups of owners. The port proves one inequality by induction on the
tree. If L is the probability of a mistaken alarm against i starting at the
current node, then for every real c,

    2cL ≤ c² · p / wᵢ + ∑ over j ≠ i of wⱼ.

Here the weights are nonnegative and p > 0 implies wᵢ > 0. The quotient
is taken to be zero when p = wᵢ = 0, as in Lean. At an alarm
leaf with a wrong selection the rivals' weights sum to at least wᵢ. The
bound follows from (c − wᵢ)² ≥ 0. At a draw owned by i, the updating rule
keeps p/wᵢ constant on positive-probability continuations with positive
alarm chance. On a supported child with zero alarm chance its contribution
is zero. An unsupported draw by i names i immediately. On other
draws the two terms preserve their conditional means.

At the root, with k players, this reads pc² − 2Lc + k − 1 ≥ 0 for every c.
The discriminant gives L² ≤ (k − 1)p. This argument also covers p = 0
and k = 1. The no-player case is handled separately in the main theorem.

The tree reveals coordinates of a joint action in sequence to do the
probability calculation. [`Tree.block_prob` and `Tree.block_expect`][detection]
recover the simultaneous product experiment and its deviating counterpart.
The actual players gain no within-round observations.

### From an alarm to a promise

An [`Offer`][promises] of a payoff u has a tolerance e and a test T. For
each rule assigning blame the proof has to supply one profile that works
through a tail of horizons. Honest play earns at least uᵢ − e − Kp, where
K = 2B + 6. A deviator's upper bound is uᵢ + e plus K times the mistaken
alarm probability for an associated sampling plan.

That sampling plan may depend on the deviation. The selector works against
all sampling plans, so it can be chosen **before** the profile. This is what
keeps the order of quantifiers intact. `Offer.anchor` takes the prescribed
payoff at one sufficiently late horizon as a bounded reference vector,
obtaining the error

    2e + (2B + 6) · (p + √((k − 1)p)).

The offered u itself need not lie in the reward box. Replacing it by an
actual expected payoff is what gives the bounded vector needed for
compactness.

## Promises and recurrent play

Call a state *solved* if it satisfies `Statewise`. Assume some state is
unsolved. This is a property of the game throughout the contradiction
argument. [`exists_data`][potential] chooses a genuine fixed target at
each solved state. At an unsolved state the stored default is the punishment
vector m(s), and the field justifying equilibrium play there is conditional
on that state being solved. This prevents a circular appeal to existence at
a successor state.

### How hard is it to offer a payoff?

[`HasCost` and `cost`][promises] measure the tradeoff between approximation
error and the chance of an alarm. For small slack η, an admissible cost
d ≥ 0 requires the following. Whenever d < δ ≤ 1 and ξ > 0, there is a
test with δp ≤ d and an offer with tolerance δ + 7η + ξ. Take the infimum
over d. This definition allows arbitrarily close witnesses. It makes no
assumption that an optimal test exists.

Why should an unsolved state have positive cost? If d < δ² then p < δ.
With η ≤ δ and ξ small, the anchor error above tends to zero with δ.
Arbitrarily cheap offers would therefore solve the state, even if the
offered payoff kept changing. Finiteness makes the gap uniform over the
unsolved states. This is `cost_gap`.

At one round let x be the product distribution of actions, Y the current
promise, and W(a,t) tomorrow's promise after joint action a and successor
state t. A [`Feasible`][promises] choice has three requirements.

1. On a supported joint move, each successor label obeys its state's
   requirements. Solved states have actual continuation guarantees.
2. Conditional on any own action used with positive probability, player i's
   expected next promise is Yᵢ. Other players still randomize independently.
3. For an omitted action, the expected punishment value at the successor
   is at most Yᵢ + 6η. An observed departure can trigger the cap.

The second condition implies E[W] = Y. The first round's bounded reward
contributes vanishingly little to a long average. Since there are only
finitely many first-round outcomes, the continuation plans can use a common
horizon threshold. Joining their tests bounds the current cost by expected
successor cost, counting solved states at zero.
`Feasible.shifted_cost` proves this even after a small common translation
of the promises, which lets the proof smooth the cost functions.

### Why introduce a potential?

Smoothing, a small quadratic correction, and a common linear perturbation
give a smooth function Vₛ for each state. Write Live(t,y) = Vₜ(y) at
unsolved t and 0 at solved t. For some λ > 0, the `drop` field of
[`Potential`][potential] gives

    Vₛ(Y) + λ · (Pr(t solved) + E[‖W − Y‖₂²]) ≤ E[Live(t,W)].

Each unsolved state's potential is positive. The square comes from
E[‖W‖₂²] = ‖Y‖₂² + E[‖W − Y‖₂²]. A linear perturbation preserves the mean
identity. The slack in the construction also pays for reaching solved
states.

Imagine all successor potentials are bounded by h > 0 and today's potential
is h. The inequality leaves no room for loss. Every successor of positive
probability must be unsolved, have potential h and carry **exactly the same
payoff vector Y**. [`Potential.closed`][potential] gives this conclusion
for the ordinary one-stage equilibrium with continuation labels u(t).

This exposes the machine problem again. A closed class may pass the same
promise around forever. A numerical promise circulating inside it says
nothing yet about the rewards the players actually earn. Two questions
remain.

- When can the players live on their stage rewards inside a recurrent class?
- How does the proof find a class with the required incentives, given all
  the ways players might leave?

We answer these in that order.

## Turning prices into play

Here is the main change in the construction. In [`Rows.occupation`][old-top]
and the [guardian argument][old-guardian], Schiffner takes limits of
approximate invariant occupations. An occupation specifies how often
states and prescriptions are used. Invariance means that the expected
mass entering each state equals the mass there. [`Menu.best_mean`][old-menu]
uses this balance to control a finite schedule.

The port derives the needed schedule directly from a test on prices.
It still has to establish the incentive and communication assumptions.
The argument below explains the test, how the game supplies it, and why it
controls all players at once.

### What can a price certify?

Fix a class C where the punishment vector is the same c at every state.
A move x at s is a product of mixed actions. It is *safe* at tolerance ρ if
it stays in C and every unilateral action gives expected successor punishment
at most cᵢ + ρ. This is [`Admits`][potential] with reference c. At ρ = 0
call it exactly safe. Assume the class communicates by safe moves at every
positive tolerance. The routes may depend on ρ.

Write r(x) for the expected reward vector and f(s) for a real price attached
to each state. Define

    Δₓf = Eₓ[f(next state)] − f(s)
    profit(x) = w · (r(x) − c) + Δₓf.

Price changes telescope in expectation. Over n dates they contribute only
the expected final price minus the initial one. So a positive constant e
with profit(x) < −e on **every** exactly safe move would be strong evidence
against sustaining c for the nonnegative weights w.

The expectation in Δₓf matters. Suppose A pays 0 and sends play to B or C
with equal probability. B pays 2, C pays 0, and both return to A. The mean
over a two-round cycle is (0 + ½ · 2 + ½ · 0)/2 = ½. Selecting the better
successor would give 1. A price must value the whole transition, including
the bad outcome.

### Why no such prices exist

The game must rule out precisely this uniform negative margin for every
choice of f and w ≥ 0. Two parts of the proof reach this test. Both use the fact that a real
function on a nonempty finite class has a maximum.

**When the perturbed moves stay inside.** [`Guardian.prepare`][guardian]
provides an exactly safe move in each state satisfying the discounted
Bellman lower inequalities for all players simultaneously. Let bᵢ(s) be
the discounted value minus cᵢ. For each small γ > 0, those inequalities
give

    0 ≤ Eₓ[bᵢ(t)] − bᵢ(s) + γ · (rᵢ(x) − cᵢ − bᵢ(s)).

Weight by wᵢ ≥ 0, sum, and put F(s) = w · b(s) − γf(s). Then

    0 ≤ ΔₓF + γ · (profit(x) − w · b(s)).

At a maximizer of F in C, ΔₓF ≤ 0. The values converge to c uniformly on
the finite class, so w · b(s) tends to zero. If every safe move lost at
least e, the right side would be negative for all sufficiently small γ.
This is [`Guardian.statewise`][guardian-occupation].

**When perturbations may leak out.** In [`Sound.top` and `no_max`][top]
an isolated family of equilibria has nonzero index, which ensures a nearby
equilibrium after a small perturbation. A maximizer over C can now have
positive expected price change because some successors lie outside C.
The proof needs a strict loss proportional to the exit probability.
It bounds the leakage and the change caused by reweighting opponents by
that loss. It also matches the proposed weights w using player-specific
discount ratios and the strictly positive weights of the exit test. For
each state, sufficiently small perturbations exclude it as a maximizer.
There are finitely many states, so a single sufficiently small parameter
excludes them all. This is impossible.

The [exit estimates below](#what-a-rare-exit-reveals) supply the proportional
loss. The second argument would fail if the error were merely small in
absolute terms while the exit probability could be even smaller.

### Why one target works for everyone

So far the test uses w ≥ 0 and asks whether all moves are bad relative to
c. A schedule needs one attainable target b ≥ c and control of both positive
and negative discrepancies from b. Choosing a new target for each weight
vector would leave a gap.

[`target_of_no_loss`][reward-bounds] uses the M. Riesz extension theorem.
Consider affine functions L(y) = u · y + t that satisfy, for some w ≥ 0
and prices f, on every exactly safe move,

    L(r(x)) ≥ w · (r(x) − c) + Δₓf.

These functions form a cone. A negative constant in it would contradict
the price test. Every affine function belongs after adding a sufficiently
large constant, since rewards are bounded. Evaluation on constants
therefore extends to a linear functional that is nonnegative on the cone.

A linear functional on affine functions that fixes constants is evaluation
at one point b. Its i-th coordinate is the functional applied to y ↦ yᵢ.
Now y ↦ yᵢ − cᵢ belongs to the cone, so bᵢ ≥ cᵢ. Bounded rewards give
|bᵢ| ≤ B. Finally, suppose for some **signed** u, prices f and e > 0,

    u · (r(x) − b) + Δₓf ≥ e   on every exactly safe move.

Then L(y) = u · (y − b) − e belongs to the cone using weights zero and
prices −f. Yet L(b) = −e. This contradiction is the signed test used in
[`statewise_of_no_prices`][prices]. The point b is fixed before choosing
any routing tolerance. Enlarging the permitted menu to include routes
safe at positive tolerance relative to b preserves the test, since it still
contains all the original exactly safe moves.

### A bad block supplies its own prices

Fix u. Let Vₖ(s) now denote the **minimum expected total scalar error**
u · (reward − b) over k rounds of admissible moves. This Vₖ is a finite
horizon value, separate from the smooth potential. We have V₀ = 0 and,
for every admissible first move x at s,

    Vₖ₊₁(s) ≤ u · (r(x) − b) + Eₓ[Vₖ(t)].

Subtract Vₖ(s) and sum over k from 0 to n−1. Put F = V₀ + ⋯ + Vₙ₋₁.
The left side telescopes.

    Vₙ(s) ≤ n · (u · (r(x) − b)) + ΔₓF.

If Vₙ were positive everywhere in C, its minimum there would be positive.
Weights n · u and prices F would violate the signed test. Hence at least
one start has Vₙ(s) ≤ 0. This short argument is
[`Menu.best_some`][schedule].

**What about a different starting state?** `Menu.span` bounds differences
between optimal values using positive-probability routes between states.
The bound may deteriorate as the safety tolerance shrinks, but at fixed
tolerance it is independent of n. The proof fixes the tolerance first.
`Menu.uniform_scalar` then bounds the optimal scalar error from every start.

**How do the scalar bounds become a vector bound?** To choose the next block,
use the vector of expected cumulative errors so far as u. If the next block
adds v, the cross term in

    ‖u + v‖₂² = ‖u‖₂² + 2u · v + ‖v‖₂²

is precisely the quantity the scalar optimization controls. With n blocks
of length n, [`Menu.blocks` and `Menu.schedule`][schedule] bound the squared
total error by a constant times n³. The square of the length is n⁴, so
the average error tends to zero. The block choices use expected errors
computed from the starting state. At each date a deterministic table names
a product distribution for the current state. No common random draw is
needed to choose among tables.

### Why would anyone follow the schedule?

An expected payoff calculation alone gives no incentive guarantee.
`Menu.cycle` records the unfinished part of the schedule and a bounded bias
that accounts for its remaining expected rewards. At a restart the bias
returns to zero. The drift of today's reward plus next bias minus current
bias is within ρ of b.

[`Plan.score`][monitor] measures how much choosing one particular action
changes the expected reward plus next bias, relative to the prescription.
The prescribed mean score is zero. Each player has a public budget,

    new budget = old budget + ρ − score of the observed action.

An unsupported action triggers an immediate alarm. Otherwise running a
budget below zero triggers one. The barrier estimate in `exposure_mean`
controls the sum of D/(D + budget) over players still using their prescribed
distributions. Under a unilateral deviation it applies to all the other
players. This keeps the expected cost of false alarms small even against
a strategic opponent.

If the deviator stays within budget, the scores already bound their gain.
If correctly identified, the cap and the safety inequalities bound their
continuation payoff. [`Plan.honest`, `Plan.deviation` and `Plan.anchor`][monitor]
combine these cases. First make 3ρ smaller than the requested error, then
choose a large initial budget, then a horizon that absorbs the fixed budget,
bias and transient punishment costs. The resulting plan works for the
entire tail. This monitoring argument and the earlier finite-tree selector
serve different purposes. One implements a schedule, the other turns
offers into anchors during the cost construction.

## What a rare exit reveals

We now turn to the other half of the proof. Suppose a group C of unsolved
states shares a promise w and the potentials agree near w. This agreement
is proved from communication and the one-step inequality in
[`Potential.common`][potential]. Some later arguments inherit agreement
from a larger class, even after communication has changed.

An exit may require several players to switch actions simultaneously.
For example, if two independent switches each have probability p and only
the pair can cause an exit, the exit probability is p². An error of order p
would overwhelm any useful information about the exit. We need an estimate
on the scale of the actual exit probability.

### Correcting the promises on stays

Use q here for the probability of exit in a single round. For one player
and an own action a, put

    pₐ = conditional probability of exit given a
    dₐ = expected change in that player's promise on exits given a,
         with zero contribution on stays
    D  = average of dₐ over the player's action distribution.

Offer the original continuation on exits. On stays add hₐ to this player's
coordinate of w, where

    hₐ = (D − dₐ) / (1 − pₐ).

Then dₐ + (1 − pₐ)hₐ = D for every supported action. The player is
indifferent in expectation and the stay corrections have weighted mean
zero. The correction can depend on a because the joint move is public
before the next round.

**What if pₐ = 1?** [`Kernel.Admissible` and `Kernel.balance`][correction]
require either uniformly small conditional hazards on support or zero
conditional excess for every supported action of this player. In the
second case D = 0 and the correction is zero, including on certain exits.
The proof handles this case separately. It never cancels a zero denominator.

### Where the port saves a second-moment argument

Suppose every exit changes this coordinate by at most M in absolute value.
Then |D| ≤ qM and |dₐ| ≤ pₐM. Multiplying the absolute correction by
the probability of staying cancels the denominator. Averaging gives

    E[(1 − pₐ)|hₐ|] = E[|D − dₐ|] ≤ 2qM.

This is [`Kernel.stay_abs`][correction]. There are two separate estimates
here. A uniform bound makes each correction small enough to use
differentiability. The first-moment bound makes the **average** error small
on the much finer scale q. In [`Rare.stays_bound`][taylor] the linear terms
cancel exactly, and the remaining error is at most ε · |I| · 2qM for
arbitrarily small ε once the corrections are small enough.

[Schiffner's `Kernel.second_moment` and `directional`][old-correction]
retain an additional variance and absorption term. The port derives the
weaker [`Potential.direction`][direction]. For a conditional exit law μ,
exterior promises u(t) and mean exit displacement y = Eμ[u(t) − w], it gives

    derivative of Vₛ at w in direction y ≤ Eμ[Live(t,u(t))] − Vₛ(w).

Here μ is held fixed while departures become rare. A *minimal departure*
uses a set J of changed actions that can leave C, with no proper subset
able to do so. If each member independently switches with probability p,
the exit mass scales by p raised to the power |J| and its conditional
distribution stays the same. For a unilateral minimal departure the
directional argument also requires indifference of the sole departing
player on average. See [`MinimalExit.departure` and `MinimalExit.direction`][coalition].

### Does the lost term matter?

Take a larger pending set H in which the promise has height h. All states
outside H have strictly lower live potential. Let C be a bottom communicating
class of the graph of admissible moves inside H, with a little extra slack.
A bottom class has no outgoing edge in this graph.

If a minimal exit from C always landed within H, a small independent
perturbation would still satisfy the graph's incentive bounds and have a
positive chance of leaving C inside H. This gives a forbidden edge. Thus
some exit mass must leave H. The conditional mean of the successor
potential is strictly below h, and the displayed derivative is strictly
negative. These are [`MinimalExit.escapes`, `Block.exit_low` and
`Block.sign`][block-exit].

This is where the strict sign comes from. The original quadratic correction
is still present in `Potential.drop` and the equality argument in
`Potential.closed`. The simplification concerns the derivative estimate.

### How to count overlapping exits once

Imagine that either Alice and Bob or Bob and Carol together can trigger
an exit. When all three switch, both explanations apply. Adding the two
events directly would count the outcome twice.

[`Isolation.Model.assign`][isolation] assigns each joint outcome with
positive exit weight to one minimal trigger. It fixes the selected
coordinates and lets the others follow the reference distribution. In
this experiment any supported exit must have the same tag. Its tagged
coordinates are a subset of the fixed ones, since a free coordinate cannot
produce an unsupported action with positive probability. A proper subset
would contradict minimality.

Consequently the assigned part has the full strict loss at the reference
distribution for each tested trigger. Continuity preserves the inequality
nearby. If a trigger uses a strictly inferior action, that action is absent
from every sufficiently accurate nearby best response. Summing the disjoint
parts and using compactness gives a common positive loss per unit of exit
probability. This replaces the comparison of vanishing products in
[`RareGroups`][old-groups].

One useful specialization is [`bottom_share`][nested-basic]. For a bottom
class B inside C, under the stated slack and minimality conditions there is
d > 0 with

    d · Pr(leave B) ≤ Pr(leave C).

It follows from `bottom_loss` using the negative indicator of leaving C.
The statement still makes sense when both probabilities vanish.

## Choosing continuation regions together

The proof now has to find the right recurrent class or show that a proposed
obstruction can be avoided. This is the role of topology. Here is the main
dependency to keep in mind.

> Choosing a payoff region for state A changes what an action leading to
> A is worth in state B. That can change which region is available in B.
> If B can lead back to A, the choices have to be made together.

### What the index measures

In an unsolved state the possible promises lie in the box from mᵢ(s) − η
to B + 1 in each coordinate. At a height h, consider the connected pieces
of the part of this box with Vₛ < h. At a solved state use the singleton
containing its fixed target. A [`Data.Tuple`][allocation] chooses one piece
at every state.

Choose a representative u(t) from each piece. In the auxiliary game at s,
a player's score for an action is the expected uᵢ(t) after that action
against the other players' mixes. [`ordinary` and `output`][potential]
deliberately omit the current reward. The recurring-class argument above
is what eventually justifies this omission.

An equilibrium of that auxiliary game has an output vector. Collect the
equilibria whose outputs land in a given piece. The [local index][index]
uses Brouwer degree to assign a number to this collection when it is
isolated. Three properties do the work.

- The whole equilibrium set has index 1.
- Indices add over disjoint isolated parts.
- A nonzero index forces existence, and an isolated part with nonzero index
  retains equilibria nearby under sufficiently small continuous changes.

The index can be negative. One unit of index can represent a whole
continuum of equilibria. While representatives vary inside their pieces,
the potential bounds prevent an output from crossing the separating
boundary. [`Data.Tuple.N_eq`][allocation] makes the selected index
independent of those representatives.

**A small simplification.** Subtracting the same constant from all of one
player's action scores preserves the projected response map itself. The
projection onto the probability simplex shifts its threshold by that
constant. Thus [`ind_sub_const`][index] gets equality of indices directly.
[`shift_index` in the supplement][old-shift] interpolates between the two
score systems and proves constancy along the interpolation.

### What happens at a critical height?

The proof makes one small common linear perturbation of the potentials.
[Morse theory on the faces of the boxes][generic] gives finitely many
critical heights. Critical points in different states can share a height
when they are the same payoff vector. This is exactly when treating the
states independently would be hazardous.

The [component classification][levels] relates the closed sublevel Vₛ ≤ h
to the strict sublevel Vₛ < h. A piece may be born at a single point, may
come from one strict component, or may join two distinct strict components
at a saddle. Descending through the last case requires selecting a side.

At a saddle there is a direction e along which moving a little either way
lowers the potential. Suppose a public random quantity Z could change
tomorrow's promise by a small multiple of Ze while keeping the conditional
mean zero for each relevant supported action. The incentive equalities
would survive. The potential would fall on every nonzero change, contradicting
the one-step bound at the common promise. [`Region.freeze`][saddles]
makes this precise. Two applications explain the unusually rigid structure
of the remaining game.

1. Center an indicator of a successor state conditional on the joint action.
   It must vanish on support. Each supported joint action has a deterministic
   successor.
2. Multiply centered indicators of two different players' actions.
   Independence makes the relevant conditional means vanish. Two players
   genuinely mixing would make the product nonzero on some supported outcome.
   Hence at most one player can genuinely mix.

These conclusions hold locally under the hypotheses of `Region.deterministic`
and `Region.one_controller`. The original game can have arbitrary stochastic
transitions and many mixing players elsewhere.

### One controller and the protective mix

The relevant equilibria can now be grouped into [rectangles][rectangles].
A rectangle lists allowed actions for each player, with at most one player
able to vary their choice. Call that player the controller. A protective
mix for the controller keeps the reference score nonnegative against each
single opponent's departure when the other opponents play their designated
actions. This is a test on an auxiliary score.

[Schiffner's auxiliary game][old-guardian-game] gives opponents incentives
to test damaging moves. The port instead uses a continuous sequence of
adjustments in [`exists_product_descent`][law]. Start from the designated
actions and the candidate controller mix. Visit each opponent deviation.
Move the opponent's distribution towards it by a continuously chosen amount
whenever doing so strictly lowers the controller's expected score. Keep
the previous changes. The controller's marginal stays fixed.

[`Guardian.select`][guardian] applies equilibrium existence to the resulting
continuous scores. At the reference payoffs the baseline score is at most
zero. The minmax inequality and the controller's best responses make the
final score at least zero. Each actual change would have strictly decreased
it. Thus there were no changes at all, and every deviation was tested against
the original opponents. This yields simultaneous protection. Compactness
and strict exclusion of outside actions give the nearby version used by
`Guardian.prepare`.

### How the states choose sides

Call the two sides high and low and let X be the states assigned high.
The names describe the two ends of the direction e. Different players may
prefer different ends. In a rectangle with a genuine controller, a controller
who prefers high chooses it if **any** available action reaches X. A
controller who prefers low ends up high only if **all** available actions
reach X. With one available joint move the two rules agree. In either case
the high outcome is monotone as X grows. See [`switchRow`][genericGame]
and [`Row.One`][rows].

[`Block.Family.binary`][switch] expresses the high index at state s as

    Jₛ(X) = fixed contribution at s + number of rectangles choosing high.

If the total index is Nₛ, low gets Nₛ − Jₛ(X). The fixed contribution can
have either sign. For example, a fixed contribution of −1, three switching
rectangles and total index 1 give high index 1 when two rectangles choose
high. The low index at this state is then zero. Assigning the state low
would fail even though one rectangle chose low.

A further restriction comes from possible obstructions. For every nonempty
block of states assigned the same side, some state must have strictly more
index on that side than the number of rows the obstruction can claim.
[`Switching.Data.binary`][switching] solves the finite problem.

- Start with X empty. Maintain that any high-side test touching a state
  already moved high will still pass under every future enlargement.
- If a low block fails, move that entire block high. Old tests stay protected.
  For a new conflicting test, inclusion-exclusion would force too many
  rows to be claimed on both sides at an overlapping state.
- The overlap condition rules this out. Each move strictly enlarges X,
  so the procedure ends. Singleton tests give positive selected indices.

Here is the arithmetic of the middle step. Let Y be a future high set
containing X and the newly moved block. At an overlapping state s, failure
on the low side requires at least Nₛ − Jₛ(X) rows. Failure of the new high
test requires at least Jₛ(Y) rows. Both sets consist of rows switching from
low to high between X and Y. Their union has size at most Jₛ(Y) − Jₛ(X).
The two failures together require at least Nₛ rows in their intersection.
A single state of the overlap with fewer shared rows suffices to prevent
this conflict.

Why does the overlap condition hold in the game? This is where the two
types of obstruction must meet. One tracks the consequences of restricting
a recurrent class repeatedly. The other tracks rectangles with a protected
controller. [`Sources.arrivals`][incoming] supplies a **common pool of
rectangles** to both. If both sides could claim enough of the same rows,
a bottom class of their retained moves would support a controller
certificate persisting just above the level. [`Certified.pairing`][pairing]
excludes this using the choice of the upper regions. Two separate counts
would miss a conflict involving one obstruction of each type.

For the incoming index calculation, [`Wall.index`][saddle-index] shows that
the relevant local contribution is 0 or 1. The proof first gives excluded
actions a small bonus, so survival forces strict inequalities for them.
It then pulls the allowed mix towards a protective one. The proof that a
nearby equilibrium cannot escape the selected piece needs a bound on the
controller's losses. [`Wall.compare_allowed`][saddle-estimate] assigns each
outside joint move to one player who left the rectangle. Each outcome is
counted once even if several players moved.

## Why the descent ends

The hardest part to follow is the direction of the proof. The selection
of payoff regions travels **down** through the critical heights. To show
that the next selection is possible, the proof shows that a putative
obstruction would travel **up** to a height where it has already been
excluded.

### What is carried upwards?

One kind of obstruction is a collection of the protected action rectangles
just discussed. The other remembers how the class has been restricted as
different players' payoff coordinates reach lower faces of the box. Lean
calls the latter data a [`File`][rebase]. The following points explain why
it holds more than a set of states.

**An equilibrium of the auxiliary game must stay inside.** Suppose certain
coordinates are tight, meaning their minimum αᵢ in the chosen regions
satisfies αᵢ + η = mᵢ(s) throughout the class. The [`Device`][nested-basic]
construction modifies the continuation scores in an auxiliary game. For
each action it interpolates between a low and a high score according to
the risk of leaving. At a small scale r the score starts changing at
risk r/2 and reaches its high value at r. Only then do opponents' action
weights start changing, reaching their full adjustment at 2r. These are
mathematical tests on distributions. Actual play still uses the prescribed
independent draws.

The modified scores dominate the relevant punishment comparison. The
one-step minmax property gives every positive-weight player a nonnegative
best score at an equilibrium. Hence the aggregate score is nonnegative.
Near the selected equilibria, the minimal-departure tests bound this
aggregate above by −d times the exit probability for some d > 0, provided
each action played with positive probability is within ξ of a best response
for some fixed ξ > 0. An equilibrium meets that condition exactly. The two
bounds force every nearby equilibrium to have exit probability zero.
[`Sound.positive`, `Sound.loss` and
`Varies.number_near`][bounds] turn this into isolation and stability of
the selected index. `Sound.control` also bounds the error caused by
reweighting by a constant times the actual exit probability.

To see why normalization causes no blowup, let x be one marginal, let a be
its positive multiplier and let y be the normalized reweighting. For a
function f with |f| ≤ M, center at the new mean. Then

    Eₓ[a · (f − Eᵧ[f])] = 0
    Eᵧ[f] − Eₓ[f] = Eₓ[(a − 1) · (f − Eᵧ[f])].

The difference is bounded by 2M Eₓ[|a − 1|]. A multiplier changes only
on actions whose conditional exit probability exceeds r, so their total
probability is at most Pr(exit)/r. [`tilt_marginal` and `tilt_product`][law]
apply this calculation one player at a time. First fix r. The perturbation
used to challenge a price system can then be made small relative to the
resulting constant.

**Why remember the earlier class?** A move can leave a smaller class while
remaining inside the old one. The meaning of a low-risk action may therefore
change. Each entry remembers its scope, upper and lower scores, and rank.
Successive corrections have sizes r², r⁴, r⁶, … for small r, so that a new
constraint can be activated without using up the earlier strict bounds.
The proof tracks the index while [introducing a constraint][charge],
[changing the risk calculation][rebase] and [moving the exterior
labels][contact]. It cannot simply discard the states that have been
removed and assume all earlier tests still hold.

For example, when restricting from C to B, the proof gradually adds a
charge to a newly tight player's score for entering C outside B. At any
positive charge, an equilibrium that stays inside C would give this player
a negative score if it visited the removed states with positive probability.
The minmax comparison guarantees a nonnegative best score. Thus it already
stays inside B. The endpoint with zero charge uses the original selection
on C. [`Cut.shrink` and `Cut.transfer`][charge] justify this transition,
including the uniform estimates as the charge tends to zero.

**Where do the weights come from?** At a local minimum the signs of the
derivative on the faces of the box determine nonnegative weights. For a
coordinate that becomes binding, the relevant contact point has that
coordinate at its minimum. The [direction estimates][branch-direction]
convert the derivative inequality into restrictions on the weighted exit
payoffs. For a single departing player, the required equality of their
mean excess lets the proof change their own coefficient without changing
the comparison. This explains the separate unilateral test.

### A smaller obstruction simplifies the induction

On an interval without critical heights, the coordinate minima of selected
regions can be followed continuously from the appropriate side. Passing to
a limit can lose routes of positive probability. The proof distinguishes
communication at **every** slack above 2η from communication at **some**
slack strictly between η and 2η. The first survives the relevant limit.
The second gives room to continue locally. If the second fails, the
[`strongComm_or_cut` lemma][branch] finds a smaller bottom class.

[Schiffner's `File.ascent`][old-ascent] invokes an induction that allows
restarts after such a cut. The port's [`File.ascent`][shift] minimizes the
cardinality of an admissible obstruction **over the whole remaining
interval**, allowing its starting height and regions to vary. The original
obstruction is a candidate, and only finitely many subsets occur. A later
proper restriction would itself give a candidate of smaller cardinality.
This lets the continuation use a single class. The work proving that a
restriction carries the right tests and index is still essential.

At a critical endpoint the proof records the incoming obstruction before
processing new floor contacts. [`Data.Boundary`][offers] distinguishes
these arrivals from an obstruction at an ordinary height.

### What prevents an obstruction at the top?

Above all the boxes, every unsolved state has one region and total index 1.
Its coordinate minima are exactly mᵢ(s) − η. A nested obstruction there
must account for every player, since an unrecorded player would have to
satisfy mᵢ(s) < αᵢ + η. The weights needed in the price argument are now
positive.

One last issue is communication at arbitrarily small positive tolerance.
[`bottom_routes`][potential] chooses bottom classes at slacks approaching
η from above. Among finitely many state subsets one class recurs arbitrarily
close to η. For any requested positive tolerance, a sufficiently late
occurrence supplies the routes. The class is fixed while the routes may
change. This avoids assuming a positive limiting probability on any given
edge.

[`File.Present.top`][rebase] restricts to such a class and invokes the
leaking version of the price argument. The [guardian case][guardian-occupation]
uses the safe version. Both give a statewise solution in a class of unsolved
states. Thus neither obstruction is possible at the top.

### Crossing a critical height

Take a successful choice above the next critical height a. Success means
that the selected indices of all unsolved states are positive and the
appropriate boundary obstructions are absent. By upward continuation of
obstructions, there is an avoiding choice at each sufficiently close height
above a. We need the existence of one such choice at each height.

At height a some choices are settled and others remain pending in a finite
set H. The invariant [`Event.Protected`][offers] says that under **every**
completion with positive indices any remaining obstruction must be
contained in H. Protecting only the current representatives would be
insufficient, because fixing another state changes the auxiliary games.

There are three possibilities.

1. **A transient state.** If no ordinary equilibrium there stays in H,
   [`Phase.transient`][switch] fixes a strict component with positive index
   and removes the state from H.
2. **A split.** In a bottom class with two branches the simultaneous
   switching argument selects sides. [`Offers.select`][offers] leaves
   enough index that an obstruction intersecting the newly fixed class
   would require more rows than are available. Remove the class from H.
3. **A birth.** The relevant closed component is just the critical point.
   There is no lower branch to choose there. Instead,
   [`Phase.Birth.upper`][birth] constructs the data of an obstruction in
   every compatible choice sufficiently close above a. The restriction
   and continuation argument produces a regular obstruction there. This
   contradicts [`Event.Approach`][offers], which supplies an avoiding
   choice at those heights.

In the first two cases H strictly shrinks. At H empty, protection excludes
every possible obstruction since each is nonempty. The third case is
impossible. This is the logic of [`Event.descend_arrivals`][offers].

### The final contradiction

[`Descent.solved`][offers] uses only a finite set of heights. Include the
initial successful height together with all critical heights and take the
smallest successful one, h. Suppose s is still unsolved.

Minimize its potential over the closure of the chosen strict component.
The minimum is strictly below h because the component contains points of
height below h. It is positive because s is unsolved. The minimum gives
a critical point on the appropriate face of the box. Thus at least one
positive critical height lies below h.

Take the largest such height a. The interval between a and h contains no
critical heights. The regular continuation and critical crossing just proved
give success at a, contradicting the choice of h. This rules out every
unsolved state. [`Nested.Sources.descent`][incoming] supplies the hypotheses
for the two families of obstructions together. [`uniform_equilibrium`][existence]
now applies the reduction to one fixed target and one profile at each accuracy.

Returning to the machine, the proof never licenses eternal postponement
on the strength of a promised continuation. If the choices keep play in
a class, the argument must exhibit stage rewards, a schedule that earns
them, and a bound on the gain from departing.

## Comparing the formalizations

For a first look in Lean, import the public module. These commands inspect
the declarations that a user of the library sees.

```lean
import MathEconLib.GameTheory.Stochastic

open MathEconLib.GameTheory.Stochastic

#check Game.ofTables
#print Game.IsUniformEquilibriumPayoff
#print Game.Delivers
#check Game.uniform_equilibrium
#check Game.exists_uniformEquilibriumPayoff
#print axioms Game.uniform_equilibrium
```

The following table pairs original arguments with the places to inspect
in this port. The links in the middle column refer to the pinned supplement.

| Question | Schiffner | MathEconLib |
| --- | --- | --- |
| Which quantifiers are public? | [`uniform_equilibrium`][old-existence] and [`Paper.Statement`][old-statement] | [`IsUniformEquilibriumPayoff`][uniform] and [`uniform_guarantees`][test] |
| How is one target fixed? | [`fixed_target`][old-reduction] | [`fixed_target`][basic] uses the same compactness argument |
| How does a punishment handle a negative increment? | [`advance` and `refund`][old-tracker] | [`F_left`][tracker] and [`lower_zero`][punish] allow a negative balance |
| Who triggered an alarm? | [`telescope` and `miss_bound`][old-detection] | [`weighted`][detection] proves a single inductive inequality |
| How does recurrence produce payoffs? | [`occupation`][old-top] and [`best_mean`][old-menu] | [`target_of_no_loss`][reward-bounds] and [`best_some`][schedule] use prices |
| What does a rare exit cost? | [`second_moment`][old-correction] and [`Potential.direction`][old-direction] | [`stay_abs`][correction] and [`Rare.stays_bound`][taylor] use a first moment |
| What if exit causes overlap? | [`strict_loss`][old-groups] | [`assign` and `local_bound`][isolation] partition the outcomes |
| How is a controller protected? | [`protective`][old-guardian-game] | [`Guardian.select`][guardian] tests a continuous sequence of adjustments |
| How is an index preserved under a score shift? | [`shift_index`][old-shift] | [`ind_sub_const`][index] proves equality of the projected maps |
| Can we continue with one state class? | [`ascent_with_cuts`][old-cuts] | [`File.ascent`][shift] chooses a smallest obstruction first |
| How do simultaneous choices work? | [`Data.binary`][old-switching] | [`Data.binary`][switching] retains the finite switching argument |
| Why must descent terminate? | [`Descent.solved`][old-descent] | [`Descent.solved`][offers] retains the minimal-height contradiction |

### Scope of the comparison

The original [`UE.Game.uniform_equilibrium`][old-existence] accepts any
supplied bound R on absolute rewards. The port uses the bound G.B in the
game record. With R = G.B the expanded conclusions agree, including the
strict upper cutoff q₀ < 1. [`Game.ofTables`][api] supplies the sum of
absolute reward entries as a convenient bound. A tighter valid nonnegative
bound can be used when constructing the game. The zero reward table is
allowed. With no players the payoff inequalities are vacuous, a case
handled explicitly in the proof.

[`Paper.uniform`][old-statement] derives a separate normalized finite-table
specification with its own probability and expectation definitions. The
[MathEconLib test][test] expands the two equilibrium guarantees but shares
the library's strategies, streams and evaluations. It also prints the
axioms of both public existence theorems. The test should be read together
with the definitions of the [stage process][basic] and [product law][product].

The [external comparison with UniformEquilibrium][audit] proves the
state-independent conjecture using Schiffner's original library. Its Lean
bridge converts chronological histories into newest-first lists, transports
every local deviation in the reverse direction, and proves equality of
expected averages for all profiles. The step from gain bounds to target
caps was given above. That bridge and its independent kernel replay belong
to the external audit. This guide compares the port at the source level
and does not claim a second cross-library Lean proof or replay.

The general theorem here allows any finite number of states and competing
exit lotteries. The proof uses Brouwer degree and simultaneous selection
of regions for the general case. It establishes existence without giving
an algorithm for computing a profile, a memory bound or a practical horizon
cutoff.

[abel]: ../MathEconLib/ForMathlib/Analysis/Abel.lean
[algebra]: ../MathEconLib/ForMathlib/Analysis/Variation/Algebra.lean
[allocation]: ../MathEconLib/GameTheory/Stochastic/Allocation/Basic.lean
[api]: ../MathEconLib/GameTheory/Stochastic.lean
[archive]: https://doi.org/10.5281/zenodo.25130585
[audit]: https://github.com/elazarg/UniformEquilibrium/blob/e961e55364766e00b8006a9a56ab667a4071a63d/docs/audits/SCHIFFNER_UNIFORM_EQUILIBRIUM.md
[basic]: ../MathEconLib/GameTheory/Stochastic/Basic.lean
[birth]: ../MathEconLib/GameTheory/Stochastic/Nested/Birth.lean
[block-exit]: ../MathEconLib/GameTheory/Stochastic/BlockExit.lean
[bounds]: ../MathEconLib/GameTheory/Stochastic/Nested/Bounds.lean
[branch]: ../MathEconLib/GameTheory/Stochastic/Branch/Basic.lean
[branch-direction]: ../MathEconLib/GameTheory/Stochastic/Branch/Direction.lean
[charge]: ../MathEconLib/GameTheory/Stochastic/Nested/Charge.lean
[coalition]: ../MathEconLib/GameTheory/Stochastic/Coalition.lean
[conjecture]: https://github.com/elazarg/UniformEquilibrium/blob/e961e55364766e00b8006a9a56ab667a4071a63d/UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean
[contact]: ../MathEconLib/GameTheory/Stochastic/Nested/Contact.lean
[continuation]: ../MathEconLib/GameTheory/Stochastic/Continuation.lean
[correction]: ../MathEconLib/Probability/Correction.lean
[crossings]: ../MathEconLib/ForMathlib/Analysis/Variation/Crossings.lean
[detection]: ../MathEconLib/Probability/Detection.lean
[direction]: ../MathEconLib/GameTheory/Stochastic/Direction.lean
[discounted]: ../MathEconLib/GameTheory/Stochastic/Discounted/Basic.lean
[existence]: ../MathEconLib/GameTheory/Stochastic/Existence.lean
[generic]: ../MathEconLib/ForMathlib/Analysis/Morse/Basic.lean
[genericGame]: ../MathEconLib/GameTheory/Stochastic/Allocation/Groups.lean
[guardian]: ../MathEconLib/GameTheory/Stochastic/Guardian/Basic.lean
[guardian-occupation]: ../MathEconLib/GameTheory/Stochastic/Guardian/Occupation.lean
[incoming]: ../MathEconLib/GameTheory/Stochastic/Nested/IncomingStrict.lean
[index]: ../MathEconLib/GameTheory/Stochastic/Index/Basic.lean
[isolation]: ../MathEconLib/Probability/Isolation.lean
[law]: ../MathEconLib/Probability/FinDist/Law.lean
[levels]: ../MathEconLib/ForMathlib/Analysis/Morse/Levels.lean
[monitor]: ../MathEconLib/GameTheory/Stochastic/Occupation/Basic.lean
[nested-basic]: ../MathEconLib/GameTheory/Stochastic/Nested/Basic.lean
[offers]: ../MathEconLib/GameTheory/Stochastic/Allocation/Offers.lean
[old-ascent]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/NestedAscent.lean
[old-correction]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/Correction.lean
[old-cuts]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/BranchCuts.lean
[old-descent]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/AllocationGlobal.lean
[old-detection]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/Detection.lean
[old-direction]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/Direction.lean
[old-existence]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/Existence.lean
[old-groups]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/RareGroups.lean
[old-guardian]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/TopGuardianOccupation.lean
[old-guardian-game]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/TopGuardianGame.lean
[old-menu]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/OccupationMenu.lean
[old-reduction]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/Reduction.lean
[old-shift]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/NestedBirthIndex.lean
[old-statement]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/uniform-equilibrium/Statement.lean
[old-switching]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/Switching.lean
[old-top]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/TopOccupation.lean
[old-tracker]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/878e6e48907f1b212a71941d79bf5ababb417b1e/lean/UniformEquilibrium/DiscountedTracker.lean
[original]: https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/tree/878e6e48907f1b212a71941d79bf5ababb417b1e
[pairing]: ../MathEconLib/GameTheory/Stochastic/Guardian/Ascent.lean
[potential]: ../MathEconLib/GameTheory/Stochastic/Potential.lean
[prices]: ../MathEconLib/GameTheory/Stochastic/Occupation/Prices.lean
[product]: ../MathEconLib/Probability/FinDist/Simplex.lean
[promises]: ../MathEconLib/GameTheory/Stochastic/Promises.lean
[punish]: ../MathEconLib/GameTheory/Stochastic/Discounted/Uniform.lean
[rebase]: ../MathEconLib/GameTheory/Stochastic/Nested/Rebase.lean
[rectangles]: ../MathEconLib/GameTheory/Stochastic/Rectangles.lean
[reward-bounds]: ../MathEconLib/ForMathlib/Analysis/RewardBounds.lean
[rows]: ../MathEconLib/ForMathlib/Combinatorics/RestrictedRows.lean
[saddle-estimate]: ../MathEconLib/GameTheory/Stochastic/Index/SaddleEstimate.lean
[saddle-index]: ../MathEconLib/GameTheory/Stochastic/Index/Saddle.lean
[saddles]: ../MathEconLib/GameTheory/Stochastic/Saddles.lean
[schedule]: ../MathEconLib/GameTheory/Stochastic/Occupation/Implementation.lean
[shift]: ../MathEconLib/GameTheory/Stochastic/Nested/Shift.lean
[switch]: ../MathEconLib/GameTheory/Stochastic/Allocation/Switch.lean
[switching]: ../MathEconLib/ForMathlib/Combinatorics/Switching.lean
[taylor]: ../MathEconLib/GameTheory/Stochastic/ExitTaylor.lean
[test]: ../MathEconLibTest/GameTheory/Stochastic.lean
[top]: ../MathEconLib/GameTheory/Stochastic/Top/Perturbation.lean
[tracker]: ../MathEconLib/ForMathlib/Analysis/DiscountedTracker.lean
[uniform]: ../MathEconLib/GameTheory/Stochastic/UniformPayoff.lean
[variation]: ../MathEconLib/GameTheory/Stochastic/Discounted/Variation.lean
