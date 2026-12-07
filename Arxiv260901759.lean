module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-!
# Resolution of the High-Girth Distance-k Conjecture

This file resolves the High-girth Distance-`k` Conjecture of Kardes and Rossman
(`arXiv:2609.01759`, Conjecture 6.6), including its stronger graph distance-`k` chopping-game
formulation and its extensions to unbounded-round adaptive binary protocols, asymmetric two-round
protocols, public-coin randomized protocols, and nondeterministic terminal rectangle covers, and
establishes matching upper bounds, exact projective-plane incidence-graph benchmarks, the rooted
infinite regular tree complexity jump, exact girth-threshold sharpness, and explicit binary BCH
`k`-local `n`-hypercube Cayley quotients.

## Main results

* `hashimoto_five_term_and_bass_ihara`: exact five-term non-backtracking Hashimoto matrix-power
  expansion in spherical Chebyshev polynomials, distance-`k` projection and Moore bound above
  girth `2 * k`, and the exact even-power Bass-Ihara trace identity on permutation multigraphs.
* `hashimoto_spectral_norm_and_mixing`: mean-zero `l_2` operator-norm bounds for spherical
  Chebyshev operators and non-normal Hashimoto matrix powers together with vertex distance-`k` and
  directed-edge non-backtracking expander mixing inequalities.
* `terminal_rectangle_area_bounds`: sharp spectral upper bounds on two-sided, Ramanujan,
  one-sided, and promise-free terminal rectangles for the graph distance-`k` relation.
* `spectral_chopping_and_protocol_lower_bounds`: protocol-to-partition-to-chopping reduction and
  spectral lower bounds for the graph distance-`k` chopping game, Alice-first and Bob-first
  `d`-round protocols, unbounded-round binary protocol trees, and asymmetric two-round protocols.
* `distributional_randomized_and_nondeterministic_bounds`: uniform distance-`k` distributional
  accuracy ceiling, Yao public-coin randomized lower bound, and nondeterministic terminal
  rectangle-cover lower bound.
* `broder_shamir_nonbacktracking_expectation`: exact enumeration of cyclically reduced words and
  self-contained expected non-backtracking trace bound with joint spectral and disjoint-short-cycle
  realization for random permutation lifts.
* `exists_high_girth_expander_all_degrees`: self-contained existence of finite connected
  `n`-regular simple graphs with girth strictly greater than `2 * k` and nontrivial spectral bound
  `4 * n ^ (3 / 4)` for every `k >= 1` and every even or odd degree `n >= 257`.
* `high_girth_distance_k_conjecture`: complete affirmative resolution of Conjecture 6.6 of Kardes
  and Rossman with explicit round-dependent constant `c = 1 / (4 * d)`.
* `high_girth_chopping_and_all_model_resolution`: simultaneous explicit lower bounds across the
  graph distance-`k` chopping game, Alice-first and Bob-first `d`-round protocols, unbounded-round
  binary protocol trees, asymmetric two-round protocols, public-coin randomized protocols, and
  nondeterministic terminal rectangle covers.
* `matching_ball_coloring_upper_bounds`: one-round impossibility, two-round greedy distance-`2 * k`
  ball-coloring upper bounds, and all-round `d >= 2` chunked protocols matching `Theta((k / d) *
  log_2 n)` on every finite connected `n`-regular simple graph with girth above `2 * k`.
* `projective_plane_exact_benchmark`: exact parameters, bipartite Ramanujan spectrum, extremal
  point-side terminal rectangle area `(q + 1) ^ 2`, exact optimal asymmetric two-round alphabet
  sizes `(q ^ 2 + q + 1, q + 1)`, and constant-free binary and chopping lower bounds on the
  projective-plane incidence graph over any finite field.
* `infinite_tree_jump_and_local_indistinguishability`: structural regularity and three-round
  `Nat.clog 2 n + Nat.clog 2 (2 * k + 1) + 1` binary protocol on the infinite `n`-regular tree,
  contrasted with the `Omega(k * log_2 n)` lower bound on locally isomorphic finite graphs.
* `girth_threshold_sharpness_and_universal_lower_bound`: zero-bit solvability at girth at most
  `2 * k` via blown-up cycles and complete bipartite graphs, paired with the expansion-free
  universal `2 * log_2 n` lower bound strictly above girth `2 * k`.
* `k_local_hypercube_and_bch_cayley_quotients`: construction of connected `n`-regular `k`-local
  `n`-hypercubes from `(2 * k + 1)`-wise linearly independent `F_2` generators with Hamming
  sphere-packing and syndrome bounds, instantiated explicitly via odd-power binary BCH codes over
  `GaloisField 2 t`.
-/

namespace Arxiv260901759

/-- A deterministic `d`-round alternating communication protocol (beginning with Alice) of
maximum per-round message length `L` bits on vertex type `V`: in round `t < d`, the active
player (Alice for even `t`, Bob for odd `t`) transmits a bitstring of length at most `L`
determined by that player's input vertex and the prior transcript, and after `d` rounds each
player outputs a vertex from that player's own input and the complete transcript. -/
structure GraphDistProtocol (V : Type*) (d L : ℕ) where
  /-- Message transmitted in round `t` given the active player's vertex and prior transcript. -/
  send : Fin d → V → List (List Bool) → List Bool
  /-- Every transmitted message has length at most `L` bits. -/
  send_length_le : ∀ t v tr, (send t v tr).length ≤ L
  /-- Alice's output vertex given Alice's input `x` and the complete transcript. -/
  outA : V → List (List Bool) → V
  /-- Bob's output vertex given Bob's input `y` and the complete transcript. -/
  outB : V → List (List Bool) → V

/-- The transcript of messages produced during the first `r` alternating rounds of a protocol `P`
on input pair `(x, y)`, with Alice speaking on even rounds and Bob on odd rounds. -/
def protocolTranscript {V : Type*} {d L : ℕ} (P : GraphDistProtocol V d L)
    (x y : V) : ℕ → List (List Bool)
  | 0 => []
  | r + 1 =>
    let tr := protocolTranscript P x y r
    if h : r < d then
      tr ++ [P.send ⟨r, h⟩ (if r % 2 = 0 then x else y) tr]
    else tr

/-- A protocol `P` solves the graph distance-`k` relation on `G` if for every pair of vertices
`x, y` at distance `k` in `G`, Alice outputs a neighbor `x'` of `x` at distance `k - 1` from `y`
and Bob outputs a neighbor `y'` of `y` at distance `k - 1` from `x`. -/
def SolvesGraphDist {V : Type*} (G : SimpleGraph V) (k : ℕ) {d L : ℕ}
    (P : GraphDistProtocol V d L) : Prop :=
  ∀ x y : V, G.dist x y = k →
    let tr := protocolTranscript P x y d
    G.Adj x (P.outA x tr) ∧ G.dist (P.outA x tr) y = k - 1 ∧
    G.Adj y (P.outB y tr) ∧ G.dist (P.outB y tr) x = k - 1

/-- A protocol `P` solves the graph distance-`k` relation on `G` in the Bob-first convention if
running the alternating transcript with Bob speaking on even rounds and Alice on odd rounds yields
valid distance-reducing neighbors for both players on every distance-`k` pair. -/
def SolvesGraphDistBobFirst {V : Type*} (G : SimpleGraph V) (k : ℕ) {d L : ℕ}
    (P : GraphDistProtocol V d L) : Prop :=
  ∀ x y : V, G.dist x y = k →
    let tr := protocolTranscript P y x d
    G.Adj x (P.outA x tr) ∧ G.dist (P.outA x tr) y = k - 1 ∧
    G.Adj y (P.outB y tr) ∧ G.dist (P.outB y tr) x = k - 1

/-- A combinatorial rectangle `A x B` is two-sided terminal for the graph distance-`k` relation on
`G` if every `x in A` admits a single neighbor `x'` reducing the distance to every `y in B` at
distance `k` from `x`, and symmetrically every `y in B` admits a single neighbor `y'` reducing the
distance to every `x in A` at distance `k` from `y`. -/
def IsTerminalRect {V : Type*} (G : SimpleGraph V) (k : ℕ) (A B : Finset V) : Prop :=
  (∀ x ∈ A, ∃ x' : V, G.Adj x x' ∧ ∀ y ∈ B, G.dist x y = k → G.dist x' y = k - 1) ∧
  (∀ y ∈ B, ∃ y' : V, G.Adj y y' ∧ ∀ x ∈ A, G.dist x y = k → G.dist y' x = k - 1)

/-- A combinatorial rectangle `A x B` is one-sided (Alice-only) terminal for the graph distance-`k`
relation on `G` if every `x in A` admits a single neighbor `x'` at distance `k - 1` from every
`y in B` with `G.dist x y = k`. -/
def IsOneSidedTerminalRect {V : Type*} (G : SimpleGraph V) (k : ℕ) (A B : Finset V) : Prop :=
  ∀ x ∈ A, ∃ x' : V, G.Adj x x' ∧ ∀ y ∈ B, G.dist x y = k → G.dist x' y = k - 1

open scoped Classical in
/-- The `d`-round `m`-ary Karchmer-Wigderson partitioning game for the graph distance-`k` relation
on `G`: at each step the active player either terminates on a terminal rectangle `A x B` or
partitions `A` into `m` parts and swaps roles with `B` on every part. -/
def GraphDistPart {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    ℕ → ℕ → Finset V → Finset V → Prop
  | 0, _, A, B => IsTerminalRect G k A B
  | d + 1, m, A, B =>
    IsTerminalRect G k A B ∨
    ∃ f : V → Fin m, ∀ i : Fin m, GraphDistPart G k d m B (A.filter (fun x => f x = i))

/-- The `d`-round width-`m` graph distance-`k` chopping game `Chop^{G,=k}_{d,m}(A, B)` (Kardes and
Rossman, Definition 6.2): Spoiler either wins immediately when `A x B` is terminal, or replaces
`A` by a subset `A' <= A` of cardinality at least `|A| / m` (written `|A| <= m * |A'|`) and wins
the `(d - 1)`-round game from `(B', A')` for every subset `B' <= B` chosen by Duplicator. -/
def GraphDistChop {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    ℕ → ℕ → Finset V → Finset V → Prop
  | 0, _, A, B => IsTerminalRect G k A B
  | d + 1, m, A, B =>
    IsTerminalRect G k A B ∨
    ∃ A' ⊆ A, A.card ≤ m * A'.card ∧ ∀ B' ⊆ B, GraphDistChop G k d m B' A'

/-- An unbounded-round adaptive deterministic binary communication protocol tree on `V`, where each
internal node queries one bit from either Alice or Bob and each leaf specifies local output rules
for both players. -/
inductive BinaryGraphProtocol (V : Type*) : Type _
  | leaf (outA outB : V → V) : BinaryGraphProtocol V
  | alice (bit : V → Bool) (left right : BinaryGraphProtocol V) : BinaryGraphProtocol V
  | bob (bit : V → Bool) (left right : BinaryGraphProtocol V) : BinaryGraphProtocol V

/-- Worst-case total bit complexity (height) of a binary protocol tree. -/
def BinaryGraphProtocol.depth {V : Type*} : BinaryGraphProtocol V → ℕ
  | .leaf _ _ => 0
  | .alice _ l r => 1 + max l.depth r.depth
  | .bob _ l r => 1 + max l.depth r.depth

/-- Speaker-alternation count of a binary protocol tree given the current active speaker
(`true` for Alice, `false` for Bob). -/
def BinaryGraphProtocol.alternations {V : Type*} : Bool → BinaryGraphProtocol V → ℕ
  | _, .leaf _ _ => 0
  | true, .alice _ l r => max (l.alternations true) (r.alternations true)
  | false, .alice _ l r => 1 + max (l.alternations true) (r.alternations true)
  | false, .bob _ l r => max (l.alternations false) (r.alternations false)
  | true, .bob _ l r => 1 + max (l.alternations false) (r.alternations false)

/-- Number of Alice-first alternating message rounds used by a binary protocol tree. -/
def BinaryGraphProtocol.rounds {V : Type*} : BinaryGraphProtocol V → ℕ
  | .leaf _ _ => 0
  | T => 1 + T.alternations true

/-- Output vertex pair `(x', y')` produced by executing a binary protocol tree on `(x, y)`. -/
def BinaryGraphProtocol.eval {V : Type*} : BinaryGraphProtocol V → V → V → V × V
  | .leaf outA outB, x, y => (outA x, outB y)
  | .alice bit l r, x, y => if bit x then r.eval x y else l.eval x y
  | .bob bit l r, x, y => if bit y then r.eval x y else l.eval x y

/-- Predicate that a vertex pair `(x', y')` is a valid distance-`k` witness for `(x, y)` in `G`. -/
def IsValidDistOutput {V : Type*} (G : SimpleGraph V) (k : ℕ) (x y x' y' : V) : Prop :=
  G.Adj x x' ∧ G.dist x' y = k - 1 ∧ G.Adj y y' ∧ G.dist y' x = k - 1

/-- A binary protocol tree `T` solves the graph distance-`k` relation on `G` if `T.eval x y` is a
valid pair of distance-reducing neighbors whenever `G.dist x y = k`. -/
def SolvesBinaryGraphDist {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (T : BinaryGraphProtocol V) : Prop :=
  ∀ x y : V, G.dist x y = k →
    IsValidDistOutput G k x y (T.eval x y).1 (T.eval x y).2

/-- A deterministic two-round protocol with asymmetric alphabet sizes `(M_1, M_2)`: Alice sends a
message in `Fin M_1`, Bob outputs from `(y, m_1)` and replies with a message in `Fin M_2`, and
Alice outputs from `(x, m_2)`. -/
structure AsymTwoRoundProtocol (V : Type*) (M₁ M₂ : ℕ) where
  /-- Alice's round-one message in `Fin M_1`. -/
  msgA : V → Fin M₁
  /-- Bob's round-two message in `Fin M_2` given Bob's input and Alice's message. -/
  msgB : V → Fin M₁ → Fin M₂
  /-- Alice's output vertex given Alice's input and Bob's reply. -/
  outA : V → Fin M₂ → V
  /-- Bob's output vertex given Bob's input and Alice's message. -/
  outB : V → Fin M₁ → V

/-- An asymmetric two-round protocol `P` solves the graph distance-`k` relation on `G`. -/
def SolvesAsymTwoRound {V : Type*} (G : SimpleGraph V) (k : ℕ) {M₁ M₂ : ℕ}
    (P : AsymTwoRoundProtocol V M₁ M₂) : Prop :=
  ∀ x y : V, G.dist x y = k →
    IsValidDistOutput G k x y (P.outA x (P.msgB y (P.msgA x))) (P.outB y (P.msgA x))

open scoped Classical in
/-- A public-coin randomized binary protocol `R` indexed by a uniform finite coin space `Omega`
solves the graph distance-`k` relation on `G` with cost at most `C` bits and worst-case error at
most `eps` if every tree `R omega` has depth at most `C` and succeeds with probability at least
`1 - eps` on every distance-`k` pair `(x, y)`. -/
def SolvesPublicCoinGraphDist {V : Type*} (G : SimpleGraph V) (k C : ℕ) (ε : ℝ)
    {Ω : Type*} [Fintype Ω] (R : Ω → BinaryGraphProtocol V) : Prop :=
  (∀ ω : Ω, (R ω).depth ≤ C) ∧
  ∀ x y : V, G.dist x y = k →
    (1 - ε) * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter (fun ω : Ω =>
        IsValidDistOutput G k x y ((R ω).eval x y).1 ((R ω).eval x y).2)).card : ℝ)

/-- A graph `G` admits a nondeterministic terminal rectangle cover of size `R` for distance `k` if
there exist `R` (possibly overlapping) terminal rectangles `A_i x B_i` covering all ordered pairs
`(x, y)` with `G.dist x y = k`. -/
def HasTerminalRectCover {V : Type*} (G : SimpleGraph V) (k R : ℕ) : Prop :=
  ∃ A B : Fin R → Finset V,
    (∀ i : Fin R, IsTerminalRect G k (A i) (B i)) ∧
    ∀ x y : V, G.dist x y = k → ∃ i : Fin R, x ∈ A i ∧ y ∈ B i

open scoped Classical in
/-- Number of ordered pairs `(x, y) in A x B` at graph distance `k` in `G`. -/
noncomputable def distPairsCard {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter (fun p : V × V => G.dist p.1 p.2 = k)).card

/-- Scaled Chebyshev polynomial of the second kind `U_r` with branching parameter `q`, defined by
`U_0 = 1`, `U_1 = X`, and `U_{r+2} = X * U_{r+1} - q * U_r`. -/
noncomputable def sphericalChebU (q : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | r + 2 => Polynomial.X * sphericalChebU q (r + 1) - Polynomial.C q * sphericalChebU q r

/-- Parity-summed Chebyshev polynomial `V_r = sum_{j = 0}^{r / 2} U_{r - 2 * j}` appearing in the
five-term non-backtracking Hashimoto matrix-power identity. -/
noncomputable def sphericalChebV (q : ℝ) (r : ℕ) : Polynomial ℝ :=
  (Finset.range (r / 2 + 1)).sum (fun j => sphericalChebU q (r - 2 * j))

/-- Non-backtracking spherical polynomial `B_k` of degree parameter `n`, defined by `B_0 = 1`,
`B_1 = X`, `B_2 = X ^ 2 - n`, and `B_{k+3} = X * B_{k+2} - (n - 1) * B_{k+1}`. -/
noncomputable def sphericalChebB (n : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | 2 => Polynomial.X ^ 2 - Polynomial.C n
  | k + 3 =>
    Polynomial.X * sphericalChebB n (k + 2) - Polynomial.C (n - 1) * sphericalChebB n (k + 1)

/-- Scaled Chebyshev polynomial of the first kind `T_m` with branching parameter `q`, defined by
`T_0 = 2`, `T_1 = X`, and `T_{m+2} = X * T_{m+1} - q * T_m`, governing the Bass-Ihara trace. -/
noncomputable def sphericalChebT (q : ℝ) : ℕ → Polynomial ℝ
  | 0 => 2
  | 1 => Polynomial.X
  | m + 2 => Polynomial.X * sphericalChebT q (m + 1) - Polynomial.C q * sphericalChebT q m

/-- Type of oriented edges `(u, v)` of a simple graph `G` satisfying `G.Adj u v`. -/
abbrev DirEdge {V : Type*} (G : SimpleGraph V) : Type _ :=
  { e : V × V // G.Adj e.1 e.2 }

open scoped Classical in
/-- Real adjacency matrix `A_G : V -> V -> R` of a simple graph `G`, with `(A_G)_{u, v} = 1` when
`G.Adj u v` and `0` otherwise. -/
noncomputable def graphAdjMatrix {V : Type*} (G : SimpleGraph V) : Matrix V V ℝ :=
  fun u v => if G.Adj u v then 1 else 0

open scoped Classical in
/-- Tail incidence matrix `T : DirEdge G -> V -> R` with `T_{(u, v), w} = [u = w]`. -/
noncomputable def tailMatrix {V : Type*} (G : SimpleGraph V) : Matrix (DirEdge G) V ℝ :=
  fun e w => if e.1.1 = w then 1 else 0

open scoped Classical in
/-- Head incidence matrix `S : DirEdge G -> V -> R` with `S_{(u, v), w} = [v = w]`. -/
noncomputable def headMatrix {V : Type*} (G : SimpleGraph V) : Matrix (DirEdge G) V ℝ :=
  fun e w => if e.1.2 = w then 1 else 0

open scoped Classical in
/-- Edge-reversal involution matrix `J` on `DirEdge G` mapping `(u, v)` to `(v, u)`. -/
noncomputable def revMatrix {V : Type*} (G : SimpleGraph V) :
    Matrix (DirEdge G) (DirEdge G) ℝ :=
  fun e₁ e₂ => if e₁.1.1 = e₂.1.2 ∧ e₁.1.2 = e₂.1.1 then 1 else 0

open scoped Classical in
/-- Hashimoto non-backtracking transition matrix `H` on `DirEdge G`, with `H_{e_1, e_2} = 1` when
the head of `e_1` equals the tail of `e_2` and `e_2` is not the reversal of `e_1`. -/
noncomputable def hashimotoMatrix {V : Type*} (G : SimpleGraph V) :
    Matrix (DirEdge G) (DirEdge G) ℝ :=
  fun e₁ e₂ => if e₁.1.2 = e₂.1.1 ∧ e₂.1.2 ≠ e₁.1.1 then 1 else 0

open scoped Classical in
/-- Mean-zero adjacency spectral bound on a finite simple graph `G`: every vector `v : V -> R`
orthogonal to the all-ones vector satisfies `|<v, A_G v>| <= Lambda * ||v||_2 ^ 2`. -/
def HasSpectralBound {V : Type*} [Fintype V] (G : SimpleGraph V) (Λ : ℝ) : Prop :=
  ∀ v : V → ℝ, Finset.univ.sum v = 0 →
    |Finset.univ.sum (fun x => v x * (graphAdjMatrix G).mulVec v x)| ≤
      Λ * Finset.univ.sum (fun x => v x ^ 2)

/-- Effective Hashimoto spectral radius `rho(q, Lambda) = (Lambda + sqrt(Lambda ^ 2 - 4 * q)) / 2`
converting an adjacency bound `Lambda >= 2 * sqrt q` into the root of `rho ^ 2 - Lambda * rho + q
= 0` (with `rho = sqrt q` in the Ramanujan case `Lambda = 2 * sqrt q`). -/
noncomputable def hashimotoRadius (q Λ : ℝ) : ℝ :=
  (Λ + Real.sqrt (Λ ^ 2 - 4 * q)) / 2

/-- Single directed step in the `2 * r`-regular Schreier permutation multigraph determined by
`pi : Fin r -> Perm (Fin N)`: port `(false, j)` applies `pi j` and `(true, j)` applies
`(pi j).symm`. -/
def permStep {r N : ℕ} (π : Fin r → Equiv.Perm (Fin N)) (v : Fin N) (p : Bool × Fin r) :
    Fin N :=
  if p.1 then (π p.2).symm v else π p.2 v

/-- Adjacency matrix (with edge multiplicities) of the `2 * r`-regular permutation multigraph
generated by `pi : Fin r -> Perm (Fin N)`. -/
def permAdjMatrix {r N : ℕ} (π : Fin r → Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  fun u v => ((Finset.univ.filter (fun p : Bool × Fin r => permStep π u p = v)).card : ℝ)

/-- Hashimoto non-backtracking operator on half-edges `Fin N x (Bool x Fin r)` of the permutation
multigraph generated by `pi : Fin r -> Perm (Fin N)`. -/
def permHashimotoMatrix {r N : ℕ} (π : Fin r → Equiv.Perm (Fin N)) :
    Matrix (Fin N × (Bool × Fin r)) (Fin N × (Bool × Fin r)) ℝ :=
  fun e₁ e₂ => if permStep π e₁.1 e₁.2 = e₂.1 ∧ e₂.2 ≠ (!e₁.2.1, e₁.2.2) then 1 else 0

/-- A word `w : Fin L -> Bool x Fin r` of port labels is cyclically reduced if no cyclic step
`(i, (i + 1) mod L)` traverses a port immediately followed by its formal inverse `(!b, j)`. -/
def IsCyclicallyReducedWord {r L : ℕ} (w : Fin L → Bool × Fin r) : Prop :=
  ∀ i j : Fin L, j.1 = (i.1 + 1) % L → w j ≠ (!(w i).1, (w i).2)

/-- Canonical normalized homogeneous coordinates of points (and lines) in the projective plane
`PG(2, F)`: triples `(x_0, x_1, x_2)` whose first nonzero entry equals `1`. -/
abbrev ProjPlaneCoord (F : Type*) [Zero F] [One F] : Type _ :=
  { v : Fin 3 → F //
    v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1) }

/-- Bipartite point-line Levi incidence graph of the projective plane `PG(2, F)` on vertex type
`Bool x ProjPlaneCoord F`, connecting `(false, p)` and `(true, l)` when `p . l = 0`. -/
def projPlaneIncidenceGraph (F : Type*) [Semiring F] :
    SimpleGraph (Bool × ProjPlaneCoord F) :=
  SimpleGraph.fromRel (fun a b =>
    a.1 ≠ b.1 ∧ a.2.1 0 * b.2.1 0 + a.2.1 1 * b.2.1 1 + a.2.1 2 * b.2.1 2 = 0)

/-- Vertices of the rooted infinite `n`-regular tree, represented as non-backtracking words over
the port alphabet `Fin n` (lists with no two equal consecutive entries). -/
def InfTreeVertex (n : ℕ) : Type :=
  { w : List (Fin n) // w.IsChain (· ≠ ·) }

/-- Distinguished root vertex of `infiniteRegTree n`, given by the empty non-backtracking word. -/
def infTreeRoot (n : ℕ) : InfTreeVertex n :=
  ⟨[], List.IsChain.nil⟩

/-- The infinite `n`-regular tree on `InfTreeVertex n`, connecting each word `u` to each valid
single-port extension `a :: u`. -/
def infiniteRegTree (n : ℕ) : SimpleGraph (InfTreeVertex n) :=
  SimpleGraph.fromRel (fun u v => ∃ a : Fin n, v.1 = a :: u.1)

/-- Closed metric ball `{u : V | G.dist v u <= k}` of radius `k` centered at `v` in `G` (for
vertices reachable from `v`, implemented with `G.edist v u <= k` so unreachable vertices are
excluded even at `k = 0`). -/
def closedBallSet {V : Type*} (G : SimpleGraph V) (v : V) (k : ℕ) : Set V :=
  { u : V | G.edist v u ≤ (k : ℕ∞) }

/-- Blown-up even cycle `C_{2 * k}[bar K_r]` on `Fin (2 * k) x Fin r`, a `(2 * r)`-regular simple
graph (for `k >= 2, r >= 1`) of girth at most `2 * k`. -/
def blownUpCycleGraph (k r : ℕ) : SimpleGraph (Fin (2 * k) × Fin r) :=
  SimpleGraph.fromRel (fun u v => v.1.1 = (u.1.1 + 1) % (2 * k))

/-- Complete balanced bipartite graph `K_{n, n}` on `Bool x Fin n`, an `n`-regular simple graph of
exact girth `4` for every `n >= 2`. -/
def completeBipartiteRegGraph (n : ℕ) : SimpleGraph (Bool × Fin n) :=
  SimpleGraph.fromRel (fun u v => u.1 ≠ v.1)

/-- Induced radius-`k` Hamming ball around the origin in the `n`-dimensional Boolean hypercube,
realized on subsets `s : Finset (Fin n)` of cardinality at most `k`. -/
def hammingBallGraph (n k : ℕ) : SimpleGraph { s : Finset (Fin n) // s.card ≤ k } :=
  SimpleGraph.fromRel (fun s t => ∃ i : Fin n, i ∉ s.1 ∧ t.1 = insert i s.1)

/-- A simple graph `G` is a `k`-local `n`-hypercube (Kardes and Rossman, Definition 6.3) if for
every vertex `v`, the induced closed radius-`k` ball around `v` is graph-isomorphic to the radius-
`k` Hamming ball `hammingBallGraph n k` via an isomorphism mapping `v` to the empty subset. -/
def IsKLocalHypercube {V : Type*} (G : SimpleGraph V) (n k : ℕ) : Prop :=
  ∀ v : V, ∃ φ : G.induce (closedBallSet G v k) ≃g hammingBallGraph n k,
    ∀ u : closedBallSet G v k, (φ u).1 = ∅ → u.1 = v

/-- A family `g : Fin n -> Fin m -> ZMod 2` is `t`-wise linearly independent over `F_2` if every
nonempty subset `S <= Fin n` of cardinality at most `t` has nonzero sum `sum_{i in S} g i != 0`. -/
def IsBoundedLinearIndependent {n m : ℕ} (t : ℕ) (g : Fin n → Fin m → ZMod 2) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ t → S.sum g ≠ 0

/-- Cayley graph on the `F_2`-vector space `Fin m -> ZMod 2` generated by `g : Fin n -> Fin m ->
ZMod 2`, connecting `x` and `y` whenever `y = x + g i` for some `i : Fin n`. -/
def f2CayleyGraph {n m : ℕ} (g : Fin n → Fin m → ZMod 2) : SimpleGraph (Fin m → ZMod 2) :=
  SimpleGraph.fromRel (fun x y => ∃ i : Fin n, y = x + g i)

section

open Finset Matrix Polynomial

private noncomputable def p12_vPoly (q : ℝ) (r : ℤ) : Polynomial ℝ :=
  if 0 ≤ r then sphericalChebV q r.toNat else 0

private lemma p12_chebV_zero (q : ℝ) : sphericalChebV q 0 = 1 := by
  simp [sphericalChebV, sphericalChebU]

private lemma p12_chebV_one (q : ℝ) : sphericalChebV q 1 = X := by
  simp [sphericalChebV, sphericalChebU]

private lemma p12_chebV_add_two (q : ℝ) (r : ℕ) :
    sphericalChebV q (r + 2) = sphericalChebU q (r + 2) + sphericalChebV q r := by
  unfold sphericalChebV
  have hdiv : (r + 2) / 2 + 1 = (r / 2 + 1) + 1 := by omega
  rw [hdiv, Finset.sum_range_succ']
  have hsum : ∑ k ∈ range (r / 2 + 1), sphericalChebU q (r + 2 - 2 * (k + 1)) =
      ∑ k ∈ range (r / 2 + 1), sphericalChebU q (r - 2 * k) :=
    Finset.sum_congr rfl (fun k _ => by congr 1; omega)
  rw [hsum, Nat.mul_zero, Nat.sub_zero, add_comm]

private lemma p12_chebV_step : ∀ (q : ℝ) (r : ℕ),
    X * sphericalChebV q (r + 1) - C q * sphericalChebV q r =
      sphericalChebV q (r + 2) - if Even r then 1 else 0
  | q, 0 => by
    rw [p12_chebV_add_two, p12_chebV_one, p12_chebV_zero]
    simp [sphericalChebU]
  | q, 1 => by
    have h1 : ¬ Even (1 : ℕ) := by simp
    rw [p12_chebV_add_two q 1, p12_chebV_add_two q 0, p12_chebV_one, p12_chebV_zero, if_neg h1]
    simp only [sphericalChebU]
    ring
  | q, r + 2 => by
    have hev : Even (r + 2) ↔ Even r := by simp [Nat.even_add]
    rw [p12_chebV_add_two q (r + 1), p12_chebV_add_two q r, p12_chebV_add_two q (r + 2)]
    have ih := p12_chebV_step q r
    have hu : sphericalChebU q (r + 4) =
        X * sphericalChebU q (r + 3) - C q * sphericalChebU q (r + 2) := rfl
    rw [hu]
    by_cases hr : Even r
    · simp only [hev, hr, ↓reduceIte] at ih ⊢
      linear_combination ih
    · simp only [hev, hr, ↓reduceIte] at ih ⊢
      linear_combination ih

private lemma p12_vPoly_step (q : ℝ) (r : ℤ) (hr : -2 ≤ r) :
    X * p12_vPoly q r - C q * p12_vPoly q (r - 1) =
      p12_vPoly q (r + 1) - if 0 ≤ r + 1 ∧ Even (r + 1) then 1 else 0 := by
  by_cases h1 : r = -2
  · subst h1; simp [p12_vPoly]
  · by_cases h2 : r = -1
    · subst h2; simp [p12_vPoly, p12_chebV_zero]
    · by_cases h3 : r = 0
      · subst h3
        have hne : ¬ Even (1 : ℤ) := by simp
        simp [p12_vPoly, p12_chebV_zero, p12_chebV_one, hne]
      · have hpos : 1 ≤ r := by omega
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = (k : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
        have h0 : 0 ≤ (k : ℤ) + 1 := by omega
        have h0' : 0 ≤ (k : ℤ) + 1 - 1 := by omega
        have h0'' : 0 ≤ (k : ℤ) + 1 + 1 := by omega
        have ht1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
        have ht2 : ((k : ℤ) + 1 - 1).toNat = k := by omega
        have ht3 : ((k : ℤ) + 1 + 1).toNat = k + 2 := by omega
        have hev : Even ((k : ℤ) + 1 + 1) ↔ Even k := by
          have : (k : ℤ) + 1 + 1 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.even_coe_nat]
          simp [Nat.even_add]
        simp only [p12_vPoly, h0, h0', h0'', ht1, ht2, ht3, hev, true_and, ↓reduceIte]
        exact p12_chebV_step q k

private lemma p12_chebB_eq_sub (n : ℝ) : ∀ k : ℕ,
    sphericalChebB n (k + 2) =
      sphericalChebU (n - 1) (k + 2) - sphericalChebU (n - 1) k
  | 0 => by simp only [sphericalChebB, sphericalChebU, map_sub, map_one]; ring
  | 1 => by simp only [sphericalChebB, sphericalChebU, map_sub, map_one]; ring
  | k + 2 => by
    have ih1 := p12_chebB_eq_sub n (k + 1)
    have ih0 := p12_chebB_eq_sub n k
    have hb : sphericalChebB n (k + 4) =
        X * sphericalChebB n (k + 3) - C (n - 1) * sphericalChebB n (k + 2) := rfl
    have hu1 : sphericalChebU (n - 1) (k + 4) =
        X * sphericalChebU (n - 1) (k + 3) - C (n - 1) * sphericalChebU (n - 1) (k + 2) := rfl
    have hu0 : sphericalChebU (n - 1) (k + 2) =
        X * sphericalChebU (n - 1) (k + 1) - C (n - 1) * sphericalChebU (n - 1) k := rfl
    rw [hb, ih1, ih0, hu1, hu0]
    ring

private lemma p12_chebT_eq_sub (q : ℝ) : ∀ m : ℕ,
    sphericalChebT q (m + 2) = sphericalChebU q (m + 2) - C q * sphericalChebU q m
  | 0 => by simp only [sphericalChebT, sphericalChebU]; ring_nf
  | 1 => by simp only [sphericalChebT, sphericalChebU]; ring
  | m + 2 => by
    have ih1 := p12_chebT_eq_sub q (m + 1)
    have ih0 := p12_chebT_eq_sub q m
    have ht : sphericalChebT q (m + 4) =
        X * sphericalChebT q (m + 3) - C q * sphericalChebT q (m + 2) := rfl
    have hu1 : sphericalChebU q (m + 4) =
        X * sphericalChebU q (m + 3) - C q * sphericalChebU q (m + 2) := rfl
    have hu0 : sphericalChebU q (m + 2) =
        X * sphericalChebU q (m + 1) - C q * sphericalChebU q m := rfl
    rw [ht, ih1, ih0, hu1, hu0]
    ring

private lemma p12_bass_ihara_poly (d : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    let q := d - 1
    X * p12_vPoly q ((2 * m : ℕ) - 1 : ℤ) -
      C (2 * d) * p12_vPoly q ((2 * m : ℕ) - 2 : ℤ) +
      X * p12_vPoly q ((2 * m : ℕ) - 3 : ℤ) + 2 =
      sphericalChebT q (2 * m) := by
  intro q
  by_cases hm1 : m = 1
  · subst hm1
    have hv1 : p12_vPoly q ((2 * 1 : ℕ) - 1 : ℤ) = X := by
      simp [p12_vPoly, p12_chebV_one]
    have hv0 : p12_vPoly q ((2 * 1 : ℕ) - 2 : ℤ) = 1 := by
      simp [p12_vPoly, p12_chebV_zero]
    have hvm : p12_vPoly q ((2 * 1 : ℕ) - 3 : ℤ) = 0 := by
      simp [p12_vPoly]
    rw [hv1, hv0, hvm]
    simp only [sphericalChebT, q, map_mul, map_sub, map_one, map_ofNat]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
    have e1 : p12_vPoly q ((2 * (k + 2) : ℕ) - 1 : ℤ) = sphericalChebV q (2 * k + 3) := by
      unfold p12_vPoly
      rw [if_pos (by omega)]
      congr 1; omega
    have e2 : p12_vPoly q ((2 * (k + 2) : ℕ) - 2 : ℤ) = sphericalChebV q (2 * k + 2) := by
      unfold p12_vPoly
      rw [if_pos (by omega)]
      congr 1; omega
    have e3 : p12_vPoly q ((2 * (k + 2) : ℕ) - 3 : ℤ) = sphericalChebV q (2 * k + 1) := by
      unfold p12_vPoly
      rw [if_pos (by omega)]
      congr 1; omega
    rw [e1, e2, e3]
    have hs1 := p12_chebV_step q (2 * k + 2)
    have hs2 := p12_chebV_step q (2 * k)
    have hev1 : Even (2 * k + 2) := ⟨k + 1, by omega⟩
    have hev2 : Even (2 * k) := ⟨k, by omega⟩
    rw [if_pos hev1] at hs1
    rw [if_pos hev2] at hs2
    have hw1 : X * sphericalChebV q (2 * k + 3) =
        sphericalChebV q (2 * k + 4) - 1 + C q * sphericalChebV q (2 * k + 2) := by
      linear_combination hs1
    have hw2 : X * sphericalChebV q (2 * k + 1) =
        sphericalChebV q (2 * k + 2) - 1 + C q * sphericalChebV q (2 * k) := by
      linear_combination hs2
    have h2m : 2 * (k + 2) = (2 * k + 2) + 2 := by omega
    rw [hw1, hw2, h2m, p12_chebT_eq_sub q (2 * k + 2),
      p12_chebV_add_two q (2 * k + 2), p12_chebV_add_two q (2 * k)]
    have hcd : C (2 * d) = 2 * C q + 2 := by
      have : 2 * d = 2 * q + 2 := by simp [q]; ring
      rw [this, map_add, map_mul, map_ofNat]
    rw [hcd]
    ring

private lemma p12_abstract_five_term
    {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (d : ℝ) (A : Matrix V V ℝ) (T S : Matrix E V ℝ) (J H : Matrix E E ℝ)
    (hH : H = S * T.transpose - J)
    (hTT : T.transpose * T = d • (1 : Matrix V V ℝ))
    (_hSS : S.transpose * S = d • (1 : Matrix V V ℝ))
    (hTS : T.transpose * S = A)
    (hJT : J * T = S) (hJS : J * S = T) (hJ2 : J ^ 2 = 1) (hJsym : J.transpose = J) :
    ∀ m : ℕ, 1 ≤ m →
      H ^ m =
        S * aeval A (p12_vPoly (d - 1) ((m : ℤ) - 1)) * T.transpose -
        T * aeval A (p12_vPoly (d - 1) ((m : ℤ) - 2)) * T.transpose -
        S * aeval A (p12_vPoly (d - 1) ((m : ℤ) - 2)) * S.transpose +
        T * aeval A (p12_vPoly (d - 1) ((m : ℤ) - 3)) * S.transpose +
        ((-1 : ℝ) ^ m) • (J ^ m) := by
  have hJpow : ∀ k : ℕ, J ^ k = if Even k then 1 else J := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      by_cases hk : Even k
      · have hnk : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, hnk]
      · have hnk : Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, hnk, ← sq, hJ2]
  have hTJ : T.transpose * J = S.transpose := by
    rw [← hJsym, ← transpose_mul, hJT]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction k with
  | zero =>
    have h0 : p12_vPoly (d - 1) (((0 + 1 : ℕ) : ℤ) - 1) = 1 := by
      simp [p12_vPoly, p12_chebV_zero]
    have h1 : p12_vPoly (d - 1) (((0 + 1 : ℕ) : ℤ) - 2) = 0 := by simp [p12_vPoly]
    have h2 : p12_vPoly (d - 1) (((0 + 1 : ℕ) : ℤ) - 3) = 0 := by simp [p12_vPoly]
    rw [h0, h1, h2]
    simp only [Nat.zero_add, pow_one, map_one, map_zero, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, sub_zero, add_zero, hH]
    rw [neg_one_smul, sub_eq_add_neg]
  | succ k ih =>
    classical
    set q : ℝ := d - 1
    set m : ℕ := k + 1
    have hstep1 : A * aeval A (p12_vPoly q ((m : ℤ) - 1)) -
        q • aeval A (p12_vPoly q ((m : ℤ) - 2)) =
        aeval A (p12_vPoly q (m : ℤ)) -
          if Even m then (1 : Matrix V V ℝ) else 0 := by
      have hp := congrArg (aeval A) (p12_vPoly_step q ((m : ℤ) - 1) (by omega))
      have hr1 : (m : ℤ) - 1 - 1 = (m : ℤ) - 2 := by ring
      have hr2 : (m : ℤ) - 1 + 1 = (m : ℤ) := by ring
      rw [hr1, hr2] at hp
      have hite : (if 0 ≤ (m : ℤ) ∧ Even (m : ℤ) then (1 : Polynomial ℝ) else 0) =
          if Even m then 1 else 0 := by
        have hcoe : Even (m : ℤ) ↔ Even m := Int.even_coe_nat m
        by_cases he : Even m
        · rw [if_pos he, if_pos ⟨Int.natCast_nonneg m, hcoe.mpr he⟩]
        · rw [if_neg he, if_neg (fun h => he (hcoe.mp h.2))]
      rw [hite] at hp
      simpa only [map_sub, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, apply_ite (aeval A), map_one, map_zero] using hp
    have hstep2 : A * aeval A (p12_vPoly q ((m : ℤ) - 2)) -
        q • aeval A (p12_vPoly q ((m : ℤ) - 3)) =
        aeval A (p12_vPoly q ((m : ℤ) - 1)) -
          if ¬ Even m then (1 : Matrix V V ℝ) else 0 := by
      have hp := congrArg (aeval A) (p12_vPoly_step q ((m : ℤ) - 2) (by omega))
      have hr1 : (m : ℤ) - 2 - 1 = (m : ℤ) - 3 := by ring
      have hr2 : (m : ℤ) - 2 + 1 = (m : ℤ) - 1 := by ring
      rw [hr1, hr2] at hp
      have hev : (0 ≤ (m : ℤ) - 1 ∧ Even ((m : ℤ) - 1)) ↔ ¬ Even m := by
        have heq : (m : ℤ) - 1 = (k : ℤ) := by omega
        rw [heq, Int.even_coe_nat]
        have hm' : Even m ↔ ¬ Even k := Nat.even_add_one
        exact ⟨fun h hm0 => (hm'.mp hm0) h.2,
          fun hnm => ⟨Int.natCast_nonneg k, Classical.not_not.mp (mt hm'.mpr hnm)⟩⟩
      have hite : (if 0 ≤ (m : ℤ) - 1 ∧ Even ((m : ℤ) - 1) then (1 : Polynomial ℝ) else 0) =
          if ¬ Even m then 1 else 0 := by
        by_cases he : Even m
        · rw [if_neg (not_not.mpr he), if_neg (fun h => (hev.mp h) he)]
        · rw [if_pos he, if_pos (hev.mpr he)]
      rw [hite] at hp
      simpa only [map_sub, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, apply_ite (aeval A), map_one, map_zero] using hp
    have hmul : ∀ (X₁ X₂ : Matrix E V ℝ) (M : Matrix V V ℝ) (Y : Matrix V E ℝ),
        (X₁ * X₂.transpose) * (S * M * Y) = X₁ * ((X₂.transpose * S) * M) * Y ∧
        (X₁ * X₂.transpose) * (T * M * Y) = X₁ * ((X₂.transpose * T) * M) * Y := by
      intro X₁ X₂ M Y
      exact ⟨by simp only [Matrix.mul_assoc], by simp only [Matrix.mul_assoc]⟩
    have hJmul : ∀ (M : Matrix V V ℝ) (Y : Matrix V E ℝ),
        J * (S * M * Y) = T * M * Y ∧ J * (T * M * Y) = S * M * Y := by
      intro M Y
      constructor
      · calc J * (S * M * Y) = (J * S) * M * Y := by simp only [Matrix.mul_assoc]
          _ = T * M * Y := by rw [hJS]
      · calc J * (T * M * Y) = (J * T) * M * Y := by simp only [Matrix.mul_assoc]
          _ = S * M * Y := by rw [hJT]
    change H ^ (m + 1) = _
    rw [pow_succ', ih, hH]
    set V1 := aeval A (p12_vPoly q ((m : ℤ) - 1))
    set V2 := aeval A (p12_vPoly q ((m : ℤ) - 2))
    set V3 := aeval A (p12_vPoly q ((m : ℤ) - 3))
    have ht1 : (S * T.transpose - J) * (S * V1 * T.transpose - T * V2 * T.transpose) =
        S * (A * V1 - q • V2) * T.transpose - T * V1 * T.transpose := by
      simp only [sub_mul, mul_sub, (hmul S T V1 T.transpose).1, (hmul S T V2 T.transpose).2,
        (hJmul V1 T.transpose).1, (hJmul V2 T.transpose).2, hTS, hTT, smul_mul_assoc, one_mul]
      have hq : S * (d • V2) * T.transpose =
          S * (q • V2) * T.transpose + S * V2 * T.transpose := by
        have : d • V2 = q • V2 + V2 := by simp [q, sub_smul]
        rw [this, Matrix.mul_add, Matrix.add_mul]
      rw [hq, Matrix.mul_sub, Matrix.sub_mul]
      abel
    have ht2 : (S * T.transpose - J) * (S * V2 * S.transpose - T * V3 * S.transpose) =
        S * (A * V2 - q • V3) * S.transpose - T * V2 * S.transpose := by
      simp only [sub_mul, mul_sub, (hmul S T V2 S.transpose).1, (hmul S T V3 S.transpose).2,
        (hJmul V2 S.transpose).1, (hJmul V3 S.transpose).2, hTS, hTT, smul_mul_assoc, one_mul]
      have hq : S * (d • V3) * S.transpose =
          S * (q • V3) * S.transpose + S * V3 * S.transpose := by
        have : d • V3 = q • V3 + V3 := by simp [q, sub_smul]
        rw [this, Matrix.mul_add, Matrix.add_mul]
      rw [hq, Matrix.mul_sub, Matrix.sub_mul]
      abel
    have hsplit :
        S * V1 * T.transpose - T * V2 * T.transpose - S * V2 * S.transpose +
            T * V3 * S.transpose + (-1 : ℝ) ^ m • J ^ m =
          (S * V1 * T.transpose - T * V2 * T.transpose) -
          (S * V2 * S.transpose - T * V3 * S.transpose) +
          (-1 : ℝ) ^ m • J ^ m := by abel
    rw [hsplit, mul_add, mul_sub, ht1, ht2, hstep1, hstep2]
    have htail : (S * T.transpose - J) * ((-1 : ℝ) ^ m • J ^ m) =
        ((-1 : ℝ) ^ m) • (S * (T.transpose * J ^ m)) + ((-1 : ℝ) ^ (m + 1)) • J ^ (m + 1) := by
      rw [mul_smul_comm, sub_mul, smul_sub, Matrix.mul_assoc, pow_succ (-1 : ℝ) m, pow_succ' J m]
      simp only [mul_neg, mul_one, neg_smul, sub_eq_add_neg]
    rw [htail]
    have hi0 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    have hi1 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by push_cast; ring
    have hi2 : ((m + 1 : ℕ) : ℤ) - 3 = (m : ℤ) - 2 := by push_cast; ring
    rw [hi0, hi1, hi2]
    by_cases hevm : Even m
    · obtain ⟨t, ht⟩ := hevm
      have hm1 : (-1 : ℝ) ^ m = 1 := by rw [ht, ← two_mul, pow_mul]; norm_num
      rw [if_pos ⟨t, ht⟩, if_neg (not_not.mpr ⟨t, ht⟩), hJpow m, if_pos ⟨t, ht⟩, hm1]
      simp only [Matrix.mul_one, one_smul, sub_zero, Matrix.mul_sub, Matrix.sub_mul]
      abel
    · have hodd : Odd m := Nat.not_even_iff_odd.mp hevm
      have hm1 : (-1 : ℝ) ^ m = -1 := Odd.neg_one_pow hodd
      rw [if_neg hevm, if_pos hevm, hJpow m, if_neg hevm, hm1, hTJ]
      simp only [Matrix.mul_one, neg_smul, one_smul, sub_zero, Matrix.mul_sub, Matrix.sub_mul]
      abel

private lemma p12_abstract_proj_B
    {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (d : ℝ) (A : Matrix V V ℝ) (T S : Matrix E V ℝ) (J H : Matrix E E ℝ)
    (hH : H = S * T.transpose - J)
    (_hTT : T.transpose * T = d • (1 : Matrix V V ℝ))
    (hSS : S.transpose * S = d • (1 : Matrix V V ℝ))
    (hTS : T.transpose * S = A) (_hST : S.transpose * T = A)
    (hJT : J * T = S) (hJS : J * S = T) (hJsym : J.transpose = J) :
    ∀ k : ℕ, 1 ≤ k →
      T.transpose * (H ^ (k - 1)) * S = aeval A (sphericalChebB d k) := by
  have hTH : T.transpose * H = A * T.transpose - S.transpose := by
    rw [hH, Matrix.mul_sub, ← Matrix.mul_assoc, hTS]
    have : T.transpose * J = S.transpose := by
      rw [← hJsym, ← transpose_mul, hJT]
    rw [this]
  have hSH : S.transpose * H = (d - 1) • T.transpose := by
    rw [hH, Matrix.mul_sub, ← Matrix.mul_assoc, hSS, Matrix.smul_mul, Matrix.one_mul]
    have : S.transpose * J = T.transpose := by
      rw [← hJsym, ← transpose_mul, hJS]
    rw [this, sub_smul, one_smul]
  have haux : ∀ r : ℕ, T.transpose * (H ^ r) * S = aeval A (sphericalChebB d (r + 1)) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      rcases r with _ | _ | r
      · simp [sphericalChebB, hTS]
      · rw [pow_one, hTH, Matrix.sub_mul, Matrix.mul_assoc, hTS, hSS]
        simp [sphericalChebB, sq, Algebra.algebraMap_eq_smul_one]
      · have hr1 := ih (r + 1) (by omega)
        have hr0 := ih r (by omega)
        have hrec : T.transpose * H ^ (r + 2) * S =
            A * (T.transpose * H ^ (r + 1) * S) - (d - 1) • (T.transpose * H ^ r * S) := by
          calc T.transpose * H ^ (r + 2) * S
              = (T.transpose * H) * H ^ (r + 1) * S := by
                  rw [pow_succ' H (r + 1), ← Matrix.mul_assoc]
            _ = A * (T.transpose * H ^ (r + 1) * S) - (S.transpose * H) * H ^ r * S := by
                  rw [hTH, Matrix.sub_mul, Matrix.sub_mul, pow_succ' H r]
                  simp only [Matrix.mul_assoc]
            _ = A * (T.transpose * H ^ (r + 1) * S) - (d - 1) • (T.transpose * H ^ r * S) := by
                  rw [hSH, Matrix.smul_mul, Matrix.smul_mul]
        rw [hrec, hr1, hr0]
        change _ = aeval A (X * sphericalChebB d (r + 2) - C (d - 1) * sphericalChebB d (r + 1))
        simp only [map_sub, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
          Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_smul, one_smul]
  intro k hk
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  simpa using haux r

private lemma p12_abstract_bass_ihara
    {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (d : ℝ) (A : Matrix V V ℝ) (T S : Matrix E V ℝ) (J H : Matrix E E ℝ)
    (hH : H = S * T.transpose - J)
    (hTT : T.transpose * T = d • (1 : Matrix V V ℝ))
    (hSS : S.transpose * S = d • (1 : Matrix V V ℝ))
    (hTS : T.transpose * S = A) (hST : S.transpose * T = A)
    (hJT : J * T = S) (hJS : J * S = T) (hJ2 : J ^ 2 = 1) (hJsym : J.transpose = J)
    (hcard : (Fintype.card E : ℝ) = d * (Fintype.card V : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    Matrix.trace (H ^ (2 * m)) =
      (d - 2) * (Fintype.card V : ℝ) +
        Matrix.trace (aeval A (sphericalChebT (d - 1) (2 * m))) := by
  have h5 := p12_abstract_five_term d A T S J H hH hTT hSS hTS hJT hJS hJ2 hJsym (2 * m) (by omega)
  set q : ℝ := d - 1
  set M1 := aeval A (p12_vPoly q (((2 * m : ℕ) : ℤ) - 1))
  set M2 := aeval A (p12_vPoly q (((2 * m : ℕ) : ℤ) - 2))
  set M3 := aeval A (p12_vPoly q (((2 * m : ℕ) : ℤ) - 3))
  have hJm : ((-1 : ℝ) ^ (2 * m)) • (J ^ (2 * m)) = (1 : Matrix E E ℝ) := by
    rw [pow_mul, pow_mul, hJ2]
    simp
  rw [h5, hJm]
  simp only [trace_add, trace_sub]
  have tr1 : (S * M1 * T.transpose).trace = (A * M1).trace := by
    rw [trace_mul_cycle, hTS]
  have tr2 : (T * M2 * T.transpose).trace = d * M2.trace := by
    rw [trace_mul_cycle, hTT, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul]
  have tr3 : (S * M2 * S.transpose).trace = d * M2.trace := by
    rw [trace_mul_cycle, hSS, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul]
  have tr4 : (T * M3 * S.transpose).trace = (A * M3).trace := by
    rw [trace_mul_cycle, hST]
  have tr5 : (1 : Matrix E E ℝ).trace = d * (Fintype.card V : ℝ) := by
    simp [trace_one, hcard]
  rw [tr1, tr2, tr3, tr4, tr5]
  have hpoly : (A * M1).trace - 2 * d * M2.trace + (A * M3).trace +
      2 * (Fintype.card V : ℝ) = (aeval A (sphericalChebT q (2 * m))).trace := by
    have heq : aeval A (sphericalChebT q (2 * m)) =
        A * M1 - (2 * d) • M2 + A * M3 + (2 : ℝ) • (1 : Matrix V V ℝ) := by
      have hp := congrArg (aeval A) (p12_bass_ihara_poly d m hm).symm
      rw [hp]
      have h2 : aeval A (2 : Polynomial ℝ) = (2 : ℝ) • (1 : Matrix V V ℝ) := by
        rw [← C_ofNat, aeval_C, Algebra.algebraMap_eq_smul_one]
      simp only [map_add, map_sub, map_mul, aeval_X, aeval_C, h2,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, M1, M2, M3, q, mul_smul]
    rw [heq]
    simp [trace_add, trace_sub, trace_smul, trace_one, mul_assoc]
  linarith

open scoped Classical in
private lemma p12_simple_relations {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hreg : G.IsRegularOfDegree n) :
    let A := graphAdjMatrix G
    let T := tailMatrix G
    let S := headMatrix G
    let J := revMatrix G
    let H := hashimotoMatrix G
    H = S * T.transpose - J ∧
    T.transpose * T = (n : ℝ) • (1 : Matrix V V ℝ) ∧
    S.transpose * S = (n : ℝ) • (1 : Matrix V V ℝ) ∧
    T.transpose * S = A ∧ S.transpose * T = A ∧
    J * T = S ∧ J * S = T ∧ J ^ 2 = 1 ∧ J.transpose = J := by
  dsimp only
  have hdegL : ∀ u : V, (univ.filter (fun e : DirEdge G => e.1.1 = u)).card = n := by
    intro u
    rw [← hreg u, SimpleGraph.degree]
    refine Finset.card_bij (fun e _ => e.1.2)
      (fun e he => by
        rw [mem_filter] at he
        rw [SimpleGraph.mem_neighborFinset, ← he.2]
        exact e.2)
      (fun e₁ h₁ e₂ h₂ h => by
        rw [mem_filter] at h₁ h₂
        exact Subtype.ext (Prod.ext (h₁.2.trans h₂.2.symm) h))
      (fun v hv => by
        rw [SimpleGraph.mem_neighborFinset] at hv
        exact ⟨⟨(u, v), hv⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
  have hdegR : ∀ v : V, (univ.filter (fun e : DirEdge G => e.1.2 = v)).card = n := by
    intro v
    rw [← hreg v, SimpleGraph.degree]
    refine Finset.card_bij (fun e _ => e.1.1)
      (fun e he => by
        rw [mem_filter] at he
        rw [SimpleGraph.mem_neighborFinset, ← he.2]
        exact e.2.symm)
      (fun e₁ h₁ e₂ h₂ h => by
        rw [mem_filter] at h₁ h₂
        exact Subtype.ext (Prod.ext h (h₁.2.trans h₂.2.symm)))
      (fun u hu => by
        rw [SimpleGraph.mem_neighborFinset] at hu
        exact ⟨⟨(u, v), hu.symm⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
  have hpair : ∀ u v : V,
      (univ.filter (fun e : DirEdge G => e.1.1 = u ∧ e.1.2 = v)).card =
        if G.Adj u v then 1 else 0 := by
    intro u v
    by_cases h : G.Adj u v
    · rw [if_pos h, Finset.card_eq_one]
      refine ⟨⟨(u, v), h⟩, ?_⟩
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => Subtype.ext (Prod.ext h1 h2), fun he => by subst he; exact ⟨rfl, rfl⟩⟩
    · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro e _ ⟨rfl, rfl⟩
      exact h e.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext e₁ e₂
    simp only [hashimotoMatrix, Matrix.sub_apply, mul_apply, headMatrix, transpose_apply,
      tailMatrix,
      revMatrix, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    by_cases h1 : e₁.1.2 = e₂.1.1
    · by_cases h2 : e₂.1.2 = e₁.1.1
      · simp [h1, h2]
      · have h2' : ¬ e₁.1.1 = e₂.1.2 := fun hh => h2 hh.symm
        simp [h1, h2, h2']
    · simp [h1]
  · ext u v
    simp only [mul_apply, transpose_apply, tailMatrix, Matrix.smul_apply, one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, mul_one]; simp [mul_ite, ← ite_and, Finset.sum_boole, hdegL u]
    · rw [if_neg huv, mul_zero]
      refine Finset.sum_eq_zero (fun e _ => ?_)
      by_cases h1 : e.1.1 = u <;> simp [h1, huv]
  · ext u v
    simp only [mul_apply, transpose_apply, headMatrix, Matrix.smul_apply, one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, mul_one]; simp [mul_ite, ← ite_and, Finset.sum_boole, hdegR u]
    · rw [if_neg huv, mul_zero]
      refine Finset.sum_eq_zero (fun e _ => ?_)
      by_cases h1 : e.1.2 = u <;> simp [h1, huv]
  · ext u v
    simp only [mul_apply, transpose_apply, tailMatrix, headMatrix, graphAdjMatrix,
      ite_mul, one_mul, zero_mul, ← ite_and]
    rw [Finset.sum_boole, hpair u v]
    split_ifs <;> simp
  · ext u v
    simp only [mul_apply, transpose_apply, headMatrix, tailMatrix, graphAdjMatrix,
      ite_mul, one_mul, zero_mul, ← ite_and]
    have : (∑ x : DirEdge G, if x.1.2 = u ∧ x.1.1 = v then (1 : ℝ) else 0) =
        ∑ x : DirEdge G, if x.1.1 = v ∧ x.1.2 = u then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl (fun x _ => by simp [and_comm])
    rw [this, Finset.sum_boole, hpair v u, SimpleGraph.adj_comm]
    split_ifs <;> simp
  · ext e w
    let er : DirEdge G := ⟨(e.1.2, e.1.1), e.2.symm⟩
    have hrew : ∀ x : DirEdge G, (e.1.1 = x.1.2 ∧ e.1.2 = x.1.1) ↔ x = er := fun x =>
      ⟨fun ⟨h1, h2⟩ => Subtype.ext (Prod.ext h2.symm h1.symm),
        fun hx => by subst hx; exact ⟨rfl, rfl⟩⟩
    simp only [mul_apply, revMatrix, tailMatrix, headMatrix, hrew, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ↓reduceIte, er]
  · ext e w
    let er : DirEdge G := ⟨(e.1.2, e.1.1), e.2.symm⟩
    have hrew : ∀ x : DirEdge G, (e.1.1 = x.1.2 ∧ e.1.2 = x.1.1) ↔ x = er := fun x =>
      ⟨fun ⟨h1, h2⟩ => Subtype.ext (Prod.ext h2.symm h1.symm),
        fun hx => by subst hx; exact ⟨rfl, rfl⟩⟩
    simp only [mul_apply, revMatrix, tailMatrix, headMatrix, hrew, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ↓reduceIte, er]
  · ext e₁ e₂
    rw [sq, mul_apply]
    let er : DirEdge G := ⟨(e₁.1.2, e₁.1.1), e₁.2.symm⟩
    have hrew : ∀ x : DirEdge G, (e₁.1.1 = x.1.2 ∧ e₁.1.2 = x.1.1) ↔ x = er := fun x =>
      ⟨fun ⟨h1, h2⟩ => Subtype.ext (Prod.ext h2.symm h1.symm),
        fun hx => by subst hx; exact ⟨rfl, rfl⟩⟩
    simp only [revMatrix, hrew, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte,
      one_apply, er]
    have hrew2 : (e₁.1.2 = e₂.1.2 ∧ e₁.1.1 = e₂.1.1) ↔ e₁ = e₂ :=
      ⟨fun ⟨h1, h2⟩ => Subtype.ext (Prod.ext h2 h1), fun h => by subst h; exact ⟨rfl, rfl⟩⟩
    simp [hrew2]
  · ext e₁ e₂
    simp only [transpose_apply, revMatrix]
    have : (e₂.1.1 = e₁.1.2 ∧ e₂.1.2 = e₁.1.1) ↔ (e₁.1.1 = e₂.1.2 ∧ e₁.1.2 = e₂.1.1) := by
      tauto
    simp [this]

private lemma p12_permStep_inv {r N : ℕ} (π : Fin r → Equiv.Perm (Fin N))
    (v : Fin N) (p : Bool × Fin r) :
    permStep π (permStep π v p) (!p.1, p.2) = v := by
  rcases p with ⟨_ | _, j⟩ <;> simp [permStep]

open scoped Classical in
private lemma p12_perm_bass_ihara (r N m : ℕ) (π : Fin r → Equiv.Perm (Fin N))
    (_hr : 1 ≤ r) (hm : 1 ≤ m) :
    Matrix.trace (permHashimotoMatrix π ^ (2 * m)) =
      (2 * (r : ℝ) - 2) * (N : ℝ) +
        Matrix.trace (aeval (permAdjMatrix π) (sphericalChebT (2 * (r : ℝ) - 1) (2 * m))) := by
  let E := Fin N × (Bool × Fin r)
  let T : Matrix E (Fin N) ℝ := Matrix.of fun e w => if e.1 = w then 1 else 0
  let S : Matrix E (Fin N) ℝ := Matrix.of fun e w => if permStep π e.1 e.2 = w then 1 else 0
  let J : Matrix E E ℝ := Matrix.of fun e₁ e₂ =>
    if e₂ = (permStep π e₁.1 e₁.2, (!e₁.2.1, e₁.2.2)) then 1 else 0
  let rev : E → E := fun e => (permStep π e.1 e.2, (!e.2.1, e.2.2))
  have hrev_inv : ∀ e : E, rev (rev e) = e := fun e => by
    ext <;> simp [rev, p12_permStep_inv]
  have hrev_iff : ∀ e₁ e₂ : E, e₂ = rev e₁ ↔ e₁ = rev e₂ := fun e₁ e₂ =>
    ⟨fun h => by rw [h, hrev_inv], fun h => by rw [h, hrev_inv]⟩
  have hH : permHashimotoMatrix π = S * T.transpose - J := by
    ext e₁ e₂
    have heq : (e₂ = (permStep π e₁.1 e₁.2, (!e₁.2.1, e₁.2.2))) ↔
        (permStep π e₁.1 e₁.2 = e₂.1 ∧ e₂.2 = (!e₁.2.1, e₁.2.2)) := by
      rw [Prod.ext_iff]; simp [eq_comm]
    simp only [permHashimotoMatrix, Matrix.sub_apply, mul_apply, S, transpose_apply, T, J,
      of_apply, heq, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    by_cases h1 : permStep π e₁.1 e₁.2 = e₂.1 <;>
      by_cases h2 : e₂.2 = (!e₁.2.1, e₁.2.2) <;> simp [h1, h2]
  have hTT : T.transpose * T = (2 * (r : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext u v
    simp only [mul_apply, transpose_apply, T, of_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, mul_one, mul_ite, mul_zero]
      rw [Fintype.sum_prod_type]
      simp [two_mul]
    · rw [if_neg huv, mul_zero]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      by_cases hx : x.1 = u <;> simp [hx, huv]
  have hSS : S.transpose * S = (2 * (r : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext u v
    simp only [mul_apply, transpose_apply, S, of_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      have hcard : (univ.filter (fun e : E => permStep π e.1 e.2 = u)).card = 2 * r := by
        have hbij : (univ.filter (fun e : E => permStep π e.1 e.2 = u)).card =
            (univ : Finset (Bool × Fin r)).card :=
          Finset.card_bij (fun e _ => e.2) (fun _ _ => mem_univ _)
            (fun e₁ h₁ e₂ h₂ hp => by
              rw [mem_filter] at h₁ h₂
              refine Prod.ext ?_ hp
              have := congrArg (fun x => permStep π x (!e₁.2.1, e₁.2.2)) (h₁.2.trans h₂.2.symm)
              rw [p12_permStep_inv] at this
              rw [this, ← hp, p12_permStep_inv])
            (fun p _ => ⟨(permStep π u (!p.1, p.2), p),
              mem_filter.mpr ⟨mem_univ _, by
                simpa using p12_permStep_inv π u (!p.1, p.2)⟩, rfl⟩)
        rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      rw [if_pos rfl, mul_one]
      have : (∑ x : E, (if permStep π x.1 x.2 = u then (1 : ℝ) else 0) *
          if permStep π x.1 x.2 = u then 1 else 0) =
          ((univ.filter (fun e : E => permStep π e.1 e.2 = u)).card : ℝ) := by
        simp only [mul_ite, mul_one, mul_zero, ← ite_and, and_self, Finset.sum_boole]
      rw [this, hcard]; push_cast; rfl
    · rw [if_neg huv, mul_zero]
      refine Finset.sum_eq_zero (fun e _ => ?_)
      by_cases h1 : permStep π e.1 e.2 = u <;> simp [h1, huv]
  have hTS : T.transpose * S = permAdjMatrix π := by
    ext u v
    simp only [mul_apply, transpose_apply, T, S, of_apply, permAdjMatrix, ite_mul, one_mul,
      zero_mul]
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_boole]
  have hST : S.transpose * T = permAdjMatrix π := by
    ext u v
    simp only [mul_apply, transpose_apply, S, T, of_apply, permAdjMatrix, ite_mul, one_mul,
      zero_mul,
      ← ite_and, Finset.sum_boole, Nat.cast_inj]
    refine Finset.card_bij (fun e _ => (!e.2.1, e.2.2))
      (fun e he => by
        rw [mem_filter] at he ⊢
        refine ⟨mem_univ _, ?_⟩
        rw [← he.2.1, p12_permStep_inv, he.2.2])
      (fun e₁ h₁ e₂ h₂ hp => by
        rw [mem_filter] at h₁ h₂
        have hp' : e₁.2 = e₂.2 :=
          Prod.ext (Bool.not_inj (by simpa using congrArg Prod.fst hp))
            (by simpa using congrArg Prod.snd hp)
        exact Prod.ext (h₁.2.2.trans h₂.2.2.symm) hp')
      (fun p hp => by
        rw [mem_filter] at hp
        refine ⟨(v, (!p.1, p.2)), mem_filter.mpr ⟨mem_univ _, ?_, rfl⟩, by simp⟩
        simpa [← hp.2] using p12_permStep_inv π u p)
  have hsum_rev : ∀ (e : E) (f : E → ℝ),
      (∑ x : E, (if x = rev e then (1 : ℝ) else 0) * f x) = f (rev e) := fun e f => by
    simp only [ite_mul, one_mul, zero_mul]
    exact (Finset.sum_ite_eq' univ (rev e) f).trans (if_pos (mem_univ _))
  have hJT : J * T = S := by ext e w; exact hsum_rev e (fun x => T x w)
  have hJS : J * S = T := by
    ext e w
    exact (hsum_rev e (fun x => S x w)).trans (by simp [T, S, rev, p12_permStep_inv])
  have hJ2 : J ^ 2 = 1 := by
    ext e₁ e₂; rw [sq, mul_apply]
    have h1 := hsum_rev e₁ (fun x => if e₂ = rev x then (1 : ℝ) else 0)
    change (∑ x : E, (if x = rev e₁ then (1 : ℝ) else 0) * (if e₂ = rev x then 1 else 0)) = _
    rw [h1, hrev_inv]; simp [one_apply, eq_comm]
  have hJsym : J.transpose = J := by
    ext e₁ e₂
    change (if e₁ = rev e₂ then (1 : ℝ) else 0) = if e₂ = rev e₁ then 1 else 0
    simp [hrev_iff]
  have hcard : (Fintype.card E : ℝ) = (2 * (r : ℝ)) * (Fintype.card (Fin N) : ℝ) := by
    simp [E]; ring
  simpa using p12_abstract_bass_ihara (2 * (r : ℝ)) (permAdjMatrix π) T S J
    (permHashimotoMatrix π) hH hTT hSS hTS hST hJT hJS hJ2 hJsym hcard m hm

private def p12_isNBWalk {V : Type*} (G : SimpleGraph V) (k : ℕ) (x y : V) :
    (Fin (k + 1) → V) → Prop :=
  fun f => f 0 = x ∧ f ⟨k, Nat.lt_succ_self k⟩ = y ∧
    (∀ i : ℕ, (hi : i < k) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) ∧
    (∀ i : ℕ, (hi : i + 2 ≤ k) → f ⟨i + 2, by omega⟩ ≠ f ⟨i, by omega⟩)

open scoped Classical in
private lemma p12_proj_counts_nbWalks {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∀ (k : ℕ), 1 ≤ k → ∀ x y : V,
      ((tailMatrix G).transpose * ((hashimotoMatrix G ^ (k - 1)) * headMatrix G)) x y =
        ((univ.filter (p12_isNBWalk G k x y)).card : ℝ) := by
  have hpow : ∀ (m : ℕ) (e : DirEdge G) (y : V),
      ((hashimotoMatrix G ^ m) * headMatrix G) e y =
        ((univ.filter (fun f : Fin (m + 2) → V =>
          p12_isNBWalk G (m + 1) e.1.1 y f ∧ f 1 = e.1.2)).card : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro e y
      simp only [pow_zero, Matrix.one_mul, headMatrix]
      by_cases hey : e.1.2 = y
      · rw [if_pos hey, eq_comm, Nat.cast_eq_one, Finset.card_eq_one]
        let f₀ : Fin 2 → V := ![e.1.1, e.1.2]
        refine ⟨f₀, ?_⟩
        ext f
        rw [Finset.mem_filter, Finset.mem_singleton]; simp only [mem_univ, true_and, p12_isNBWalk]
        constructor
        · rintro ⟨⟨h0, h1, _, _⟩, h1'⟩
          ext i; fin_cases i
          · exact h0
          · exact h1'
        · rintro rfl
          refine ⟨⟨rfl, hey, ?_, ?_⟩, rfl⟩
          · intro i hi
            have : i = 0 := by omega
            subst this; exact e.2
          · intro i hi; omega
      · rw [if_neg hey, eq_comm, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro f _ ⟨⟨_, h1, _, _⟩, h1'⟩
        exact hey (h1'.symm.trans h1)
    | succ m ih =>
      intro e y
      have hassoc : (hashimotoMatrix G ^ (m + 1)) * headMatrix G =
          hashimotoMatrix G * ((hashimotoMatrix G ^ m) * headMatrix G) := by
        rw [pow_succ', Matrix.mul_assoc]
      rw [hassoc, mul_apply]
      simp_rw [ih, hashimotoMatrix, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, ← Nat.cast_sum, Nat.cast_inj]
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun s _ => Fin.cons e.1.1 s.2)
        (fun s hs => by
          simp only [mem_sigma, mem_filter, mem_univ, true_and] at hs
          rcases hs with ⟨⟨he1, he2⟩, ⟨hf0, hfl, hfadj, hfnb⟩, hf1⟩
          rw [Finset.mem_filter]; refine ⟨mem_univ _, ?_⟩
          refine ⟨⟨rfl, hfl, ?_, ?_⟩, hf0.trans he1.symm⟩
          · intro i hi
            rcases i with _ | i
            · simpa [hf0, ← he1] using e.2
            · exact hfadj i (by omega)
          · intro i hi
            rcases i with _ | i
            · change s.2 1 ≠ e.1.1
              rw [hf1]; exact he2
            · exact hfnb i (by omega))
        (fun s₁ h₁ s₂ h₂ h => by
          simp only [mem_sigma, mem_filter, mem_univ, true_and] at h₁ h₂
          have htl : s₁.2 = s₂.2 := by
            ext j
            exact congrFun h j.succ
          have he : s₁.1 = s₂.1 := by
            apply Subtype.ext; apply Prod.ext
            · rw [← h₁.2.1.1, htl, h₂.2.1.1]
            · rw [← h₁.2.2, htl, h₂.2.2]
          exact Sigma.ext he (heq_of_eq htl))
        (fun g hg => by
          have hg' := (Finset.mem_filter.mp hg).2
          rcases hg' with ⟨⟨hg0, hgl, hgadj, hgnb⟩, hg1⟩
          have hadj1 : G.Adj (g 1) (g ⟨2, by omega⟩) := hgadj 1 (by omega)
          let e' : DirEdge G := ⟨(g 1, g ⟨2, by omega⟩), hadj1⟩
          let f' : Fin (m + 2) → V := fun j => g j.succ
          refine ⟨⟨e', f'⟩, ?_, ?_⟩
          · refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hg1.symm, ?_⟩,
              mem_filter.2 ⟨mem_univ _, ⟨rfl, hgl, ?_, ?_⟩, rfl⟩⟩
            · have := hgnb 0 (by omega)
              rwa [← hg0]
            · intro i hi
              exact hgadj (i + 1) (by omega)
            · intro i hi
              exact hgnb (i + 1) (by omega)
          · ext j
            refine Fin.cases ?_ (fun _ => rfl) j
            exact hg0.symm)
  intro k hk x y
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  change ((tailMatrix G).transpose * ((hashimotoMatrix G ^ m) * headMatrix G)) x y = _
  rw [mul_apply]
  simp_rw [transpose_apply, tailMatrix, hpow, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, ← Nat.cast_sum, Nat.cast_inj, ← Finset.card_sigma]
  refine Finset.card_bij (fun s _ => s.2)
    (fun s hs => by
      simp only [mem_sigma, mem_filter, mem_univ, true_and] at hs
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have h := hs.2.1
      rwa [hs.1] at h)
    (fun s₁ h₁ s₂ h₂ h => by
      simp only [mem_sigma, mem_filter, mem_univ, true_and] at h₁ h₂
      have he : s₁.1 = s₂.1 := by
        apply Subtype.ext; apply Prod.ext
        · exact h₁.1.trans h₂.1.symm
        · rw [← h₁.2.2, h, h₂.2.2]
      exact Sigma.ext he (heq_of_eq h))
    (fun f hf => by
      simp only [mem_filter, mem_univ, true_and] at hf
      have hadj0 : G.Adj x (f 1) := by
        have := hf.2.2.1 0 (by omega)
        simpa [hf.1] using this
      refine ⟨⟨⟨(x, f 1), hadj0⟩, f⟩, ?_, rfl⟩
      rw [mem_sigma]
      exact ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, mem_filter.mpr ⟨mem_univ _, hf, rfl⟩⟩)

private def p12_walkOfFun {V : Type*} (G : SimpleGraph V) :
    ∀ (m : ℕ) (f : Fin (m + 1) → V),
      (∀ i : ℕ, (hi : i < m) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) →
      G.Walk (f 0) (f ⟨m, Nat.lt_succ_self m⟩)
  | 0, _, _ => SimpleGraph.Walk.nil
  | m + 1, f, hadj =>
    SimpleGraph.Walk.cons (hadj 0 (Nat.zero_lt_succ m))
      (p12_walkOfFun G m (fun j => f j.succ) (fun i hi => hadj (i + 1) (Nat.succ_lt_succ hi)))

private lemma p12_walkOfFun_length {V : Type*} (G : SimpleGraph V) :
    ∀ (m : ℕ) (f : Fin (m + 1) → V) (hadj), (p12_walkOfFun G m f hadj).length = m
  | 0, _, _ => rfl
  | m + 1, _, _ => by
    exact congrArg (· + 1) (p12_walkOfFun_length G m _ _)

private lemma p12_walkOfFun_support {V : Type*} (G : SimpleGraph V) :
    ∀ (m : ℕ) (f : Fin (m + 1) → V) (hadj),
      (p12_walkOfFun G m f hadj).support = (List.finRange (m + 1)).map f
  | 0, f, _ => by simp [p12_walkOfFun, List.finRange_succ]
  | m + 1, f, hadj => by
    change f 0 :: (p12_walkOfFun G m _ _).support = _
    rw [p12_walkOfFun_support G m, List.finRange_succ (n := m + 1), List.map_cons, List.map_map]
    rfl

private lemma p12_walkOfFun_mem_edges {V : Type*} (G : SimpleGraph V) :
    ∀ (m : ℕ) (f : Fin (m + 1) → V) (hadj) (u v : V),
      s(u, v) ∈ (p12_walkOfFun G m f hadj).edges →
      ∃ i : ℕ, ∃ hi : i < m,
        s(u, v) = s(f ⟨i, Nat.lt_trans hi (Nat.lt_succ_self m)⟩, f ⟨i + 1, Nat.succ_lt_succ hi⟩)
  | 0, _, _, _, _, h => by simp [p12_walkOfFun] at h
  | m + 1, f, hadj, u, v, h => by
    rcases List.mem_cons.mp h with h0 | hrest
    · exact ⟨0, Nat.zero_lt_succ m, h0⟩
    · obtain ⟨i, hi, he⟩ := p12_walkOfFun_mem_edges G m _ _ u v hrest
      exact ⟨i + 1, Nat.succ_lt_succ hi, he⟩

private lemma p12_egirth_le_of_cycleFun {V : Type*} (G : SimpleGraph V) {L : ℕ}
    (hL : 3 ≤ L) (g : Fin (L + 1) → V) (hclosed : g ⟨L, Nat.lt_succ_self L⟩ = g 0)
    (hadj : ∀ i : ℕ, (hi : i < L) → G.Adj (g ⟨i, by omega⟩) (g ⟨i + 1, by omega⟩))
    (hinj : ∀ i j : ℕ, 1 ≤ i → (hij : i < j) → (hj : j ≤ L) →
      g ⟨i, Nat.lt_succ_of_le (le_trans (le_of_lt hij) hj)⟩ ≠ g ⟨j, Nat.lt_succ_of_le hj⟩) :
    G.egirth ≤ (L : ℕ∞) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = m + 1 := ⟨L - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  let g' : Fin (m + 1) → V := fun t => g t.succ
  have hadj' : ∀ i : ℕ, (hi : i < m) → G.Adj (g' ⟨i, by omega⟩) (g' ⟨i + 1, by omega⟩) :=
    fun i hi => hadj (i + 1) (Nat.succ_lt_succ hi)
  let p0 := p12_walkOfFun G m g' hadj'
  let p : G.Walk (g 1) (g 0) := p0.copy rfl hclosed
  have hnodup : p.support.Nodup := by
    have hs : p.support = (List.finRange (m + 1)).map g' := by
      exact (p0.support_copy rfl hclosed).trans (p12_walkOfFun_support G m g' _)
    rw [hs, List.nodup_map_iff_inj_on (List.nodup_finRange _)]
    intro a _ b _ hab
    by_contra hne
    have ha2 := a.2; have hb2 := b.2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hinj (a.1 + 1) (b.1 + 1) (by omega) (by omega) (by omega) hab
    · exact hinj (b.1 + 1) (a.1 + 1) (by omega) (by omega) (by omega) hab.symm
  have hpath : p.IsPath := SimpleGraph.Walk.IsPath.mk' hnodup
  have hnoedge : s(g 0, g 1) ∉ p.edges := by
    intro hmem
    have hmem0 : s(g 0, g 1) ∈ p0.edges := p0.edges_copy rfl hclosed ▸ hmem
    obtain ⟨i, hi, he⟩ := p12_walkOfFun_mem_edges G m g' hadj' (g 0) (g 1) hmem0
    rw [Sym2.eq_iff] at he
    rcases he with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact hinj 1 (i + 2) le_rfl (by omega) (by omega) h1
    · rcases eq_or_ne i 0 with rfl | hi0
      · exact hinj 2 (m + 1) (by omega) (by omega) le_rfl (h0.symm.trans hclosed.symm)
      · exact hinj 1 (i + 1) le_rfl (by omega) (by omega) h1
  have h01 : G.Adj (g 0) (g 1) := hadj 0 (Nat.zero_lt_succ m)
  have hcyc : (SimpleGraph.Walk.cons h01 p).IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff p h01).mpr ⟨hpath, hnoedge⟩
  have hlen : (SimpleGraph.Walk.cons h01 p).length = m + 1 := by
    exact congrArg (· + 1) ((p0.length_copy rfl hclosed).trans (p12_walkOfFun_length G m g' _))
  simpa [hlen] using SimpleGraph.egirth_le_length hcyc

open scoped Classical in
private lemma p12_nbWalk_injective {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (hgirth : (m : ℕ∞) < G.egirth) {x y : V} {f : Fin (m + 1) → V}
    (hf : p12_isNBWalk G m x y f) : Function.Injective f := by
  classical
  by_contra hni
  have hex : ∃ b : ℕ, ∃ hbm : b ≤ m, ∃ a : ℕ, ∃ hab : a < b,
      f ⟨a, Nat.lt_succ_of_le (le_trans (le_of_lt hab) hbm)⟩ = f ⟨b, Nat.lt_succ_of_le hbm⟩ := by
    simp only [Function.Injective, not_forall] at hni
    rcases hni with ⟨i, j, hij, hne⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j.1, Nat.le_of_lt_succ j.2, i.1, hlt, hij⟩
    · exact ⟨i.1, Nat.le_of_lt_succ i.2, j.1, hgt, hij.symm⟩
  obtain ⟨b, hbe, hbm, a, hab, hfab⟩ :
      ∃ b : ℕ, b = Nat.find hex ∧ ∃ hbm : b ≤ m, ∃ a : ℕ, ∃ hab : a < b,
        f ⟨a, Nat.lt_succ_of_le (le_trans (le_of_lt hab) hbm)⟩ = f ⟨b, Nat.lt_succ_of_le hbm⟩ :=
    ⟨Nat.find hex, rfl, Nat.find_spec hex⟩
  have hmin : ∀ i j : ℕ, (hij : i < j) → j < b → (hj : j ≤ m) →
      f ⟨i, Nat.lt_succ_of_le (le_trans (le_of_lt hij) hj)⟩ ≠ f ⟨j, Nat.lt_succ_of_le hj⟩ := by
    intro i j hij hjb hj heq
    exact Nat.find_min hex (hbe ▸ hjb) ⟨hj, i, hij, heq⟩
  have hL3 : 3 ≤ b - a := by
    by_cases h1 : b = a + 1
    · have hadj := hf.2.2.1 a (by omega)
      have he : f ⟨a + 1, by omega⟩ = f ⟨a, by omega⟩ :=
        (congrArg f (Fin.ext (by dsimp only; omega))).trans hfab.symm
      rw [he] at hadj; exact False.elim (G.ne_of_adj hadj rfl)
    · by_cases h2 : b = a + 2
      · refine False.elim (hf.2.2.2 a (by omega) ?_)
        exact (congrArg f (Fin.ext (by dsimp only; omega))).trans hfab.symm
      · omega
  have heg := p12_egirth_le_of_cycleFun G hL3 (fun t => f ⟨a + t.1, by have := t.2; omega⟩)
    (by exact (congrArg f (Fin.ext (by dsimp only; omega))).trans hfab.symm)
    (fun i hi => by simpa [Nat.add_assoc] using hf.2.2.1 (a + i) (by omega))
    (fun i j hi1 hij hjL heq => by
      by_cases hj : j = b - a
      · have he : f ⟨a, by omega⟩ = f ⟨a + i, by omega⟩ :=
          hfab.trans ((congrArg f (Fin.ext (by dsimp only; omega))).trans heq.symm)
        exact hmin a (a + i) (by omega) (by omega) (by omega) he
      · exact hmin (a + i) (a + j) (by omega) (by omega) (by omega) heq)
  have hle : ((b - a : ℕ) : ℕ∞) ≤ (m : ℕ∞) := Nat.cast_le.mpr (by omega)
  exact not_lt_of_ge (heg.trans hle) hgirth

open scoped Classical in
private lemma p12_nbWalk_unique_le {V : Type*} (G : SimpleGraph V) {k ℓ₁ ℓ₂ : ℕ}
    (hgirth : (2 * k : ℕ∞) < G.egirth) (h1 : ℓ₁ ≤ k) (h2 : ℓ₂ ≤ k) {x y : V}
    {f₁ : Fin (ℓ₁ + 1) → V} {f₂ : Fin (ℓ₂ + 1) → V}
    (hf₁ : p12_isNBWalk G ℓ₁ x y f₁) (hf₂ : p12_isNBWalk G ℓ₂ x y f₂) :
    ℓ₁ = ℓ₂ ∧ ∀ i : ℕ, (hi1 : i ≤ ℓ₁) → (hi2 : i ≤ ℓ₂) →
      f₁ ⟨i, Nat.lt_succ_of_le hi1⟩ = f₂ ⟨i, Nat.lt_succ_of_le hi2⟩ := by
  classical
  have hg1 : (ℓ₁ : ℕ∞) < G.egirth :=
    lt_of_le_of_lt (by exact_mod_cast (show ℓ₁ ≤ 2 * k by omega)) hgirth
  have hg2 : (ℓ₂ : ℕ∞) < G.egirth :=
    lt_of_le_of_lt (by exact_mod_cast (show ℓ₂ ≤ 2 * k by omega)) hgirth
  have hinj1 : Function.Injective f₁ := p12_nbWalk_injective G hg1 hf₁
  have hinj2 : Function.Injective f₂ := p12_nbWalk_injective G hg2 hf₂
  by_contra hne
  have hdiff : ∃ d : ℕ, ∃ hd1 : d < ℓ₁, ∃ hd2 : d < ℓ₂,
      f₁ ⟨d, Nat.lt_trans hd1 (Nat.lt_succ_self ℓ₁)⟩ =
        f₂ ⟨d, Nat.lt_trans hd2 (Nat.lt_succ_self ℓ₂)⟩ ∧
      f₁ ⟨d + 1, Nat.succ_lt_succ hd1⟩ ≠ f₂ ⟨d + 1, Nat.succ_lt_succ hd2⟩ := by
    by_cases hall : ∀ t : ℕ, (ht : t ≤ min ℓ₁ ℓ₂) →
        f₁ ⟨t, Nat.lt_succ_of_le (le_trans ht (min_le_left _ _))⟩ =
        f₂ ⟨t, Nat.lt_succ_of_le (le_trans ht (min_le_right _ _))⟩
    · exfalso
      rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | heq | hgt
      · have ht := hall ℓ₁ (le_min le_rfl (le_of_lt hlt))
        rw [hf₁.2.1, ← hf₂.2.1] at ht
        have hv : ℓ₂ = ℓ₁ := by simpa using congr_arg Fin.val (hinj2 ht)
        omega
      · subst heq
        exact hne ⟨rfl, fun i hi _ => hall i (le_min hi hi)⟩
      · have ht := hall ℓ₂ (le_min (le_of_lt hgt) le_rfl)
        rw [hf₂.2.1, ← hf₁.2.1] at ht
        have hv : ℓ₁ = ℓ₂ := by simpa using congr_arg Fin.val (hinj1 ht.symm)
        omega
    · push Not at hall
      obtain ⟨s, hse, hsm, hsf⟩ : ∃ s : ℕ, s = Nat.find hall ∧
          ∃ ht : s ≤ min ℓ₁ ℓ₂,
            f₁ ⟨s, Nat.lt_succ_of_le (le_trans ht (min_le_left _ _))⟩ ≠
            f₂ ⟨s, Nat.lt_succ_of_le (le_trans ht (min_le_right _ _))⟩ :=
        ⟨Nat.find hall, rfl, Nat.find_spec hall⟩
      have hs1 : s ≤ ℓ₁ := le_trans hsm (min_le_left _ _)
      have hs2 : s ≤ ℓ₂ := le_trans hsm (min_le_right _ _)
      have hspos : 1 ≤ s := by
        rcases eq_or_ne s 0 with rfl | h0
        · exact False.elim (hsf (hf₁.1.trans hf₂.1.symm))
        · omega
      have hprev : f₁ ⟨s - 1, by omega⟩ = f₂ ⟨s - 1, by omega⟩ := by
        by_contra hpf
        exact Nat.find_min hall (hse ▸ show s - 1 < s by omega)
          ⟨le_min (by omega) (by omega), hpf⟩
      refine ⟨s - 1, by omega, by omega, hprev, fun he => hsf ?_⟩
      exact (congrArg f₁ (Fin.ext (by dsimp only; omega))).trans
        (he.trans (congrArg f₂ (Fin.ext (by dsimp only; omega))))
  rcases hdiff with ⟨d, hd1, hd2, hfd, hdiv⟩
  have hmeet : ∃ p : ℕ, d < p ∧ ∃ hp : p ≤ ℓ₁, ∃ q : ℕ, d < q ∧ ∃ hq : q ≤ ℓ₂,
      f₁ ⟨p, Nat.lt_succ_of_le hp⟩ = f₂ ⟨q, Nat.lt_succ_of_le hq⟩ :=
    ⟨ℓ₁, hd1, le_rfl, ℓ₂, hd2, le_rfl, hf₁.2.1.trans hf₂.2.1.symm⟩
  obtain ⟨p, hpe, hdp, hp1, q, hdq, hq2, hfpq⟩ :
      ∃ p : ℕ, p = Nat.find hmeet ∧ d < p ∧ ∃ hp : p ≤ ℓ₁, ∃ q : ℕ, d < q ∧ ∃ hq : q ≤ ℓ₂,
        f₁ ⟨p, Nat.lt_succ_of_le hp⟩ = f₂ ⟨q, Nat.lt_succ_of_le hq⟩ :=
    ⟨Nat.find hmeet, rfl, Nat.find_spec hmeet⟩
  have hpmin : ∀ p' q' : ℕ, d < p' → p' < p → (hp' : p' ≤ ℓ₁) → d < q' → (hq' : q' ≤ ℓ₂) →
      f₁ ⟨p', Nat.lt_succ_of_le hp'⟩ ≠ f₂ ⟨q', Nat.lt_succ_of_le hq'⟩ :=
    fun p' q' h1' h2' hp' h3' hq' heq =>
      Nat.find_min hmeet (hpe ▸ h2') ⟨h1', hp', q', h3', hq', heq⟩
  set L1 : ℕ := p - d
  set L2 : ℕ := q - d
  have hL1p : 1 ≤ L1 := by omega
  have hL2p : 1 ≤ L2 := by omega
  have hL3 : 3 ≤ L1 + L2 := by
    by_cases h11 : L1 = 1 ∧ L2 = 1
    · exfalso; apply hdiv
      exact (congrArg f₁ (Fin.ext (by dsimp only; omega))).trans
        (hfpq.trans (congrArg f₂ (Fin.ext (by dsimp only; omega))))
    · omega
  let g : Fin (L1 + L2 + 1) → V := fun t =>
    if ht : t.1 ≤ L1 then f₁ ⟨d + t.1, by omega⟩
    else f₂ ⟨q - (t.1 - L1), by have := t.2; omega⟩
  have heg := p12_egirth_le_of_cycleFun G hL3 g
    (by
      change (if ht : L1 + L2 ≤ L1 then _ else _) = (if ht : 0 ≤ L1 then _ else _)
      rw [dif_neg (by omega), dif_pos (Nat.zero_le L1)]
      have e1 : (⟨q - (L1 + L2 - L1), by omega⟩ : Fin (ℓ₂ + 1)) =
          ⟨d, Nat.lt_trans hd2 (Nat.lt_succ_self ℓ₂)⟩ := Fin.ext (by dsimp only; omega)
      have e2 : (⟨d, Nat.lt_trans hd1 (Nat.lt_succ_self ℓ₁)⟩ : Fin (ℓ₁ + 1)) =
          ⟨d + 0, by omega⟩ := rfl
      exact (congrArg f₂ e1).trans (hfd.symm.trans (congrArg f₁ e2)))
    (fun i hi => by
      by_cases hi1 : i + 1 ≤ L1
      · simp only [g, dif_pos (show i ≤ L1 by omega), dif_pos hi1]
        simpa [Nat.add_assoc] using hf₁.2.2.1 (d + i) (by omega)
      · by_cases hi0 : i = L1
        · simp only [g, hi0, dif_pos le_rfl, dif_neg (show ¬ L1 + 1 ≤ L1 by omega)]
          have he1 : f₁ ⟨d + L1, by omega⟩ = f₂ ⟨q, Nat.lt_succ_of_le hq2⟩ := by
            rw [← hfpq]; congr 1; ext; dsimp only [L1]; omega
          rw [he1]
          have ha := (hf₂.2.2.1 (q - 1) (by omega)).symm
          have e1 : (⟨q - 1 + 1, by omega⟩ : Fin (ℓ₂ + 1)) = ⟨q, Nat.lt_succ_of_le hq2⟩ :=
            Fin.ext (by dsimp only; omega)
          have e2 : (⟨q - 1, by omega⟩ : Fin (ℓ₂ + 1)) = ⟨q - (L1 + 1 - L1), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [e1, e2] at ha
        · simp only [g, dif_neg (show ¬ i ≤ L1 by omega), dif_neg hi1]
          have ha := (hf₂.2.2.1 (q - (i + 1 - L1)) (by omega)).symm
          have e1 : (⟨q - (i + 1 - L1) + 1, by omega⟩ : Fin (ℓ₂ + 1)) =
              ⟨q - (i - L1), by omega⟩ := Fin.ext (by dsimp only; omega)
          rwa [e1] at ha)
    (fun i j hi1 hij hjL heq => by
      have hp_eq : d + L1 = p := by omega
      have hq_eq : d + L2 = q := by omega
      by_cases hj1 : j ≤ L1
      · simp only [g, dif_pos (show i ≤ L1 by omega), dif_pos hj1] at heq
        have hv : d + i = d + j := Fin.val_eq_of_eq (hinj1 heq); omega
      · by_cases hi1' : i ≤ L1
        · simp only [g, dif_pos hi1', dif_neg hj1] at heq
          by_cases hiL1 : i = L1
          · have h1 : f₂ ⟨q, Nat.lt_succ_of_le hq2⟩ = f₁ ⟨d + i, by omega⟩ :=
              hfpq.symm.trans (congrArg f₁ (Fin.ext (by dsimp only; omega)))
            have hv : q = q - (j - L1) := Fin.val_eq_of_eq (hinj2 (h1.trans heq)); omega
          · by_cases hjL' : j = L1 + L2
            · have h1 : f₂ ⟨q - (j - L1), by omega⟩ =
                  f₁ ⟨d, Nat.lt_trans hd1 (Nat.lt_succ_self ℓ₁)⟩ :=
                (congrArg f₂ (Fin.ext (by dsimp only; omega))).trans hfd.symm
              have hv : d + i = d := Fin.val_eq_of_eq (hinj1 (heq.trans h1)); omega
            · exact hpmin (d + i) (q - (j - L1)) (by omega) (by omega) (by omega)
                (by omega) (by omega) heq
        · simp only [g, dif_neg hi1', dif_neg hj1] at heq
          have hv : q - (i - L1) = q - (j - L1) := Fin.val_eq_of_eq (hinj2 heq); omega)
  have hle : ((L1 + L2 : ℕ) : ℕ∞) ≤ (2 * k : ℕ∞) := by
    exact_mod_cast (show L1 + L2 ≤ 2 * k by omega)
  exact not_lt_of_ge (heg.trans hle) hgirth

open scoped Classical in
private lemma p12_nbWalk_of_dist {V : Type*} (G : SimpleGraph V) {k : ℕ} {x y : V}
    (hxy : G.dist x y = k) (hk : 1 ≤ k) :
    ∃ f : Fin (k + 1) → V, p12_isNBWalk G k x y f := by
  have hreach : G.Reachable x y := by
    by_contra hnr
    have := SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hnr)
    omega
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  rw [hxy] at hw
  refine ⟨fun t => w.getVert t.1, by simp, by simp [← hw], ?_, ?_⟩
  · intro i hi
    exact w.adj_getVert_succ (by rw [hw]; exact hi)
  · intro i hi heq
    let w1 := (w.takeUntil (w.getVert i) (w.getVert_mem_support i))
    have htake : ∀ (u v : V) (p : G.Walk u v) (m : ℕ), m ≤ p.length →
        ∃ q : G.Walk u (p.getVert m), q.length = m := by
      intro u v p m
      induction p generalizing m with
      | nil =>
        intro hm; have : m = 0 := by simpa using hm
        subst this; exact ⟨.nil, rfl⟩
      | cons ha p ih =>
        rcases m with _ | m
        · intro _; exact ⟨.nil, rfl⟩
        · intro hm
          obtain ⟨q, hq⟩ := ih m (by simpa using hm)
          exact ⟨.cons ha q, by simp [hq]⟩
    have hdrop : ∀ (u v : V) (p : G.Walk u v) (m : ℕ), m ≤ p.length →
        ∃ q : G.Walk (p.getVert m) v, q.length = p.length - m := by
      intro u v p m
      induction p generalizing m with
      | nil =>
        intro hm; have : m = 0 := by simpa using hm
        subst this; exact ⟨.nil, rfl⟩
      | cons ha p ih =>
        rcases m with _ | m
        · intro _; exact ⟨.cons ha p, rfl⟩
        · intro hm
          simpa using ih m (by simpa using hm)
    obtain ⟨q1, hq1⟩ := htake x y w i (by omega)
    obtain ⟨q2, hq2⟩ := hdrop x y w (i + 2) (by omega)
    let qshort : G.Walk x y := q1.append (q2.copy heq rfl)
    have hdl : G.dist x y ≤ qshort.length := SimpleGraph.dist_le qshort
    have hql : qshort.length = k - 2 := by
      simp [qshort, hq1, hq2, hw]; omega
    omega

private lemma p12_dist_eq_of_nbWalk {V : Type*} (G : SimpleGraph V) {k ℓ : ℕ}
    (hgirth : (2 * k : ℕ∞) < G.egirth) (hℓ : ℓ ≤ k) {x y : V}
    {f : Fin (ℓ + 1) → V} (hf : p12_isNBWalk G ℓ x y f) :
    G.dist x y = ℓ := by
  let w := (p12_walkOfFun G ℓ f hf.2.2.1).copy hf.1 hf.2.1
  have hle : G.dist x y ≤ ℓ := by
    simpa [w, p12_walkOfFun_length] using SimpleGraph.dist_le w
  set d := G.dist x y
  rcases eq_or_ne d 0 with hd0 | hd0
  · rcases eq_or_ne ℓ 0 with hℓ0 | hℓ0
    · omega
    · have hreach : G.Reachable x y := ⟨w⟩
      have hxy : x = y := by
        rcases (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0) with h | h
        · exact h
        · exact absurd hreach h
      subst hxy
      let g0 : Fin 1 → V := fun _ => x
      have hg0 : p12_isNBWalk G 0 x x g0 :=
        ⟨rfl, rfl, fun _ h => by omega, fun _ h => by omega⟩
      rw [hd0]; exact (p12_nbWalk_unique_le G hgirth hℓ (Nat.zero_le k) hf hg0).1.symm
  · obtain ⟨g, hg⟩ := p12_nbWalk_of_dist G (rfl : G.dist x y = d) (by omega)
    exact (p12_nbWalk_unique_le G hgirth (le_trans hle hℓ) hℓ hg hf).1

private lemma p12_chebB_eval_deg (n : ℝ) : ∀ k : ℕ, 1 ≤ k →
    (sphericalChebB n k).eval n = n * (n - 1) ^ (k - 1)
  | 1, _ => by simp [sphericalChebB]
  | 2, _ => by simp [sphericalChebB]; ring
  | k + 3, _ => by
    have h1 := p12_chebB_eval_deg n (k + 2) (by omega)
    have h0 := p12_chebB_eval_deg n (k + 1) (by omega)
    have hb : (sphericalChebB n (k + 3)).eval n =
        n * (sphericalChebB n (k + 2)).eval n - (n - 1) * (sphericalChebB n (k + 1)).eval n := by
      simp [sphericalChebB]
    rw [hb, h1, h0]
    have e1 : k + 3 - 1 = k + 2 := by omega
    have e2 : k + 2 - 1 = k + 1 := by omega
    have e3 : k + 1 - 1 = k := by omega
    rw [e1, e2, e3, pow_succ' (n - 1) (k + 1), pow_succ' (n - 1) k]; ring

open scoped Classical in
private lemma p12_aeval_mulVec_ones {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hreg : G.IsRegularOfDegree n) (p : Polynomial ℝ) :
    (aeval (graphAdjMatrix G) p).mulVec (fun _ => 1) = fun _ => p.eval (n : ℝ) := by
  have hA1 : (graphAdjMatrix G).mulVec (fun _ => (1 : ℝ)) = fun _ => (n : ℝ) := by
    ext x
    simp [mulVec, dotProduct, graphAdjMatrix, Finset.sum_boole, ← hreg x,
      SimpleGraph.degree, SimpleGraph.neighborFinset]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    ext x
    simp [map_add, Matrix.add_mulVec, hp, hq, eval_add]
  | monomial m a =>
    have hpow : ∀ r : ℕ, ((graphAdjMatrix G) ^ r).mulVec (fun _ => (1 : ℝ)) =
        fun _ => (n : ℝ) ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihr]
        have hsc : (fun _ : V => (n : ℝ) ^ r) = ((n : ℝ) ^ r) • (fun _ : V => (1 : ℝ)) := by
          ext; simp
        rw [hsc, Matrix.mulVec_smul, hA1]
        ext; simp [pow_succ]
    ext x
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hpow]
    simp

open scoped Classical in
private lemma p12_girth_consequences {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (n k : ℕ) (hk : 1 ≤ k) (_hn : 2 ≤ n)
    (hreg : G.IsRegularOfDegree n) (hgirth : (2 * k : ℕ∞) < G.egirth)
    (hproj : ∀ r : ℕ, 1 ≤ r →
      (tailMatrix G).transpose * (hashimotoMatrix G ^ (r - 1)) * headMatrix G =
        aeval (graphAdjMatrix G) (sphericalChebB (n : ℝ) r)) :
    (∀ x y : V, aeval (graphAdjMatrix G) (sphericalChebB (n : ℝ) k) x y =
      if G.dist x y = k then 1 else 0) ∧
    (∀ x y : V, G.dist x y = k → ∃! x' : V, G.Adj x x' ∧ G.dist x' y = k - 1) ∧
    (∀ x : V, (univ.filter (fun y : V => G.dist x y = k)).card = n * (n - 1) ^ (k - 1)) ∧
    1 + n * (range k).sum (fun j => (n - 1) ^ j) ≤ Fintype.card V := by
  have hind : ∀ r : ℕ, 1 ≤ r → r ≤ k → ∀ x y : V,
      aeval (graphAdjMatrix G) (sphericalChebB (n : ℝ) r) x y =
        if G.dist x y = r then 1 else 0 := by
    intro r hr1 hrk x y
    have hgr : (2 * r : ℕ∞) < G.egirth :=
      lt_of_le_of_lt (by exact_mod_cast (show 2 * r ≤ 2 * k by omega)) hgirth
    rw [← hproj r hr1, Matrix.mul_assoc]
    have hcnt := p12_proj_counts_nbWalks G r hr1 x y
    rw [hcnt]
    by_cases hd : G.dist x y = r
    · rw [if_pos hd, Nat.cast_eq_one, Finset.card_eq_one]
      obtain ⟨f, hf⟩ := p12_nbWalk_of_dist G hd hr1
      refine ⟨f, ?_⟩
      ext g
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun hg => ?_, fun h => h ▸ hf⟩
      have hu := (p12_nbWalk_unique_le G hgr le_rfl le_rfl hg hf).2
      ext t; exact hu t.1 (by omega) (by omega)
    · rw [if_neg hd, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ hf
      exact hd (p12_dist_eq_of_nbWalk G hgr le_rfl hf)
  have huniq : ∀ x y : V, G.dist x y = k → ∃! x' : V, G.Adj x x' ∧ G.dist x' y = k - 1 := by
    intro x y hxy
    obtain ⟨f, hf⟩ := p12_nbWalk_of_dist G hxy hk
    refine ⟨f 1, ⟨?_, ?_⟩, ?_⟩
    · have h0 := hf.2.2.1 0 (by omega)
      have h1eq : (⟨0 + 1, by omega⟩ : Fin (k + 1)) = 1 :=
        Fin.ext (by change 1 = 1 % (k + 1); rw [Nat.mod_eq_of_lt (by omega)])
      rwa [show f ⟨0, by omega⟩ = x from hf.1, h1eq] at h0
    · have h1eq : (⟨0 + 1, by omega⟩ : Fin (k + 1)) = 1 :=
        Fin.ext (by change 1 = 1 % (k + 1); rw [Nat.mod_eq_of_lt (by omega)])
      let g : Fin ((k - 1) + 1) → V := fun t => f ⟨t.1 + 1, by omega⟩
      have hg : p12_isNBWalk G (k - 1) (f 1) y g := by
        refine ⟨by dsimp only [g]; exact congrArg f h1eq, ?_, ?_, ?_⟩
        · exact (congrArg f (Fin.ext (by dsimp only; omega))).trans hf.2.1
        · intro i hi; simpa [g, Nat.add_assoc] using hf.2.2.1 (i + 1) (by omega)
        · intro i hi; simpa [g, Nat.add_assoc] using hf.2.2.2 (i + 1) (by omega)
      exact p12_dist_eq_of_nbWalk G hgirth (by omega) hg
    · rintro x' ⟨hadj, hdx'⟩
      rcases eq_or_ne k 1 with hk1 | hk1
      · subst hk1
        simp only [Nat.sub_self] at hdx'
        have hx'y : x' = y := by
          rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hdx' with h | hnr
          · exact h
          · exfalso
            have hxy1 : G.Reachable x y := by
              by_contra h'
              have := SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr h')
              omega
            exact hnr (hadj.symm.reachable.trans hxy1)
        exact hx'y.trans hf.2.1.symm
      · obtain ⟨g, hg⟩ := p12_nbWalk_of_dist G hdx' (by omega)
        let f' : Fin (k + 1) → V := fun t =>
          if ht : t.1 = 0 then x else g ⟨t.1 - 1, by omega⟩
        have hf' : p12_isNBWalk G k x y f' := by
          refine ⟨by simp [f'], ?_, ?_, ?_⟩
          · dsimp only [f']; rw [dif_neg (show k ≠ 0 by omega)]; exact hg.2.1
          · intro i hi
            rcases i with _ | i
            · simpa [f', hg.1] using hadj
            · simpa [f'] using hg.2.2.1 i (by omega)
          · intro i hi
            rcases i with _ | i
            · simp only [f', dif_neg (show (2 : ℕ) ≠ 0 by omega), dif_pos rfl]
              intro heq
              have hdg2 : G.dist x' (g ⟨1, by omega⟩) = 1 :=
                SimpleGraph.dist_eq_one_iff_adj.mpr (by simpa [hg.1] using hg.2.2.1 0 (by omega))
              let g2 : Fin ((k - 2) + 1) → V := fun t => g ⟨t.1 + 1, by omega⟩
              have hg2 : p12_isNBWalk G (k - 2) x y g2 := by
                refine ⟨by simpa [g2] using heq, ?_, ?_, ?_⟩
                · exact (congrArg g (Fin.ext (by dsimp only; omega))).trans hg.2.1
                · intro j hj; simpa [g2] using hg.2.2.1 (j + 1) (by omega)
                · intro j hj; simpa [g2] using hg.2.2.2 (j + 1) (by omega)
              have := p12_dist_eq_of_nbWalk G hgirth (by omega) hg2
              let _ := hdg2
              omega
            · simpa [f'] using hg.2.2.2 i (by omega)
        have hu := (p12_nbWalk_unique_le G hgirth le_rfl le_rfl hf' hf).2 1 hk hk
        have h1eq : (⟨1, Nat.lt_succ_of_le hk⟩ : Fin (k + 1)) = 1 :=
          Fin.ext (by change 1 = 1 % (k + 1); rw [Nat.mod_eq_of_lt (by omega)])
        rw [← h1eq, ← hu]
        simpa [f'] using hg.1.symm
  have hsph : ∀ r : ℕ, 1 ≤ r → r ≤ k → ∀ x : V,
      (univ.filter (fun y : V => G.dist x y = r)).card = n * (n - 1) ^ (r - 1) := by
    intro r hr1 hrk x
    rw [← @Nat.cast_inj ℝ]
    have hsum : ((univ.filter (fun y : V => G.dist x y = r)).card : ℝ) =
        ((aeval (graphAdjMatrix G) (sphericalChebB (n : ℝ) r)).mulVec (fun _ => 1)) x := by
      simp [mulVec, dotProduct, hind r hr1 hrk x, Finset.sum_boole]
    rw [hsum, p12_aeval_mulVec_ones G n hreg, p12_chebB_eval_deg (n : ℝ) r hr1]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    simp [hn1]
  have hmoore : 1 + n * (range k).sum (fun j => (n - 1) ^ j) ≤ Fintype.card V := by
    obtain ⟨x₀⟩ := ‹Nonempty V›
    let S : ℕ → Finset V := fun j =>
      if j = 0 then {x₀} else univ.filter (fun y : V => G.dist x₀ y = j)
    have hdisj : Set.PairwiseDisjoint (↑(range (k + 1)) : Set ℕ) S := by
      intro i hi j hj hij
      refine Finset.disjoint_left.mpr (fun y hyi hyj => ?_)
      rcases eq_or_ne i 0 with rfl | hi0
      · simp only [S, ↓reduceIte, mem_singleton] at hyi
        simp only [S, if_neg (show j ≠ 0 by omega), mem_filter] at hyj
        subst hyi; simp at hyj; omega
      · rcases eq_or_ne j 0 with rfl | hj0
        · simp only [S, ↓reduceIte, mem_singleton] at hyj
          simp only [S, if_neg hi0, mem_filter] at hyi
          subst hyj; simp at hyi; omega
        · simp only [S, if_neg hi0, if_neg hj0, mem_filter] at hyi hyj
          omega
    have hle : ((range (k + 1)).biUnion S).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    rw [Finset.card_biUnion hdisj, Finset.sum_range_succ'] at hle
    have hsc : ∑ j ∈ range k, (S (j + 1)).card = n * ∑ j ∈ range k, (n - 1) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [mem_range] at hj
      simpa [S] using hsph (j + 1) (by omega) (by omega) x₀
    have hs0 : (S 0).card = 1 := by simp [S]
    linarith
  exact ⟨hind k hk le_rfl, huniq, hsph k hk le_rfl, hmoore⟩

end

open scoped Classical in
/-- Five-term Hashimoto non-backtracking matrix-power calculus, spherical distance-`k` projection
and Moore bound above girth `2 * k`, and exact multigraph Bass-Ihara even-power trace identity. -/
theorem hashimoto_five_term_and_bass_ihara :
    (∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (n : ℕ),
      G.IsRegularOfDegree n →
        let q : ℝ := (n : ℝ) - 1
        let A := graphAdjMatrix G
        let T := tailMatrix G
        let S := headMatrix G
        let J := revMatrix G
        let H := hashimotoMatrix G
        (H = S * T.transpose - J ∧
          T.transpose * T = (n : ℝ) • (1 : Matrix V V ℝ) ∧
          S.transpose * S = (n : ℝ) • (1 : Matrix V V ℝ) ∧
          T.transpose * S = A ∧ S.transpose * T = A ∧
          J * T = S ∧ J * S = T ∧ J ^ 2 = 1) ∧
        (∀ m : ℕ, 1 ≤ m →
          H ^ m =
            S * Polynomial.aeval A (sphericalChebV q (m - 1)) * T.transpose -
            (if 2 ≤ m then
              T * Polynomial.aeval A (sphericalChebV q (m - 2)) * T.transpose +
              S * Polynomial.aeval A (sphericalChebV q (m - 2)) * S.transpose
            else 0) +
            (if 3 ≤ m then
              T * Polynomial.aeval A (sphericalChebV q (m - 3)) * S.transpose
            else 0) +
            ((-1 : ℝ) ^ m) • (J ^ m)) ∧
        (∀ k : ℕ, 1 ≤ k →
          T.transpose * (H ^ (k - 1)) * S =
            Polynomial.aeval A (sphericalChebB (n : ℝ) k)) ∧
        (∀ k : ℕ, 1 ≤ k → 2 ≤ n → [Nonempty V] → (2 * k : ℕ∞) < G.egirth →
          (∀ x y : V,
            Polynomial.aeval A (sphericalChebB (n : ℝ) k) x y =
              if G.dist x y = k then 1 else 0) ∧
          (∀ x y : V, G.dist x y = k →
            ∃! x' : V, G.Adj x x' ∧ G.dist x' y = k - 1) ∧
          (∀ x : V,
            (Finset.univ.filter (fun y : V => G.dist x y = k)).card =
              n * (n - 1) ^ (k - 1)) ∧
          1 + n * (Finset.range k).sum (fun j => (n - 1) ^ j) ≤ Fintype.card V)) ∧
    (∀ (r N m : ℕ) (π : Fin r → Equiv.Perm (Fin N)),
      1 ≤ r → 1 ≤ m →
        Matrix.trace (permHashimotoMatrix π ^ (2 * m)) =
          (2 * (r : ℝ) - 2) * (N : ℝ) +
            Matrix.trace (Polynomial.aeval (permAdjMatrix π)
              (sphericalChebT (2 * (r : ℝ) - 1) (2 * m)))) := by
  refine ⟨?_, p12_perm_bass_ihara⟩
  intro V _ G n hreg
  rcases p12_simple_relations G n hreg with
    ⟨hH, hTT, hSS, hTS, hST, hJT, hJS, hJ2, hJsym⟩
  have hproj := p12_abstract_proj_B (n : ℝ) (graphAdjMatrix G) (tailMatrix G) (headMatrix G)
    (revMatrix G) (hashimotoMatrix G) hH hTT hSS hTS hST hJT hJS hJsym
  refine ⟨⟨hH, hTT, hSS, hTS, hST, hJT, hJS, hJ2⟩, ?_, hproj, ?_⟩
  · intro m hm
    have h5 := p12_abstract_five_term (n : ℝ) (graphAdjMatrix G) (tailMatrix G) (headMatrix G)
      (revMatrix G) (hashimotoMatrix G) hH hTT hSS hTS hJT hJS hJ2 hJsym m hm
    rw [h5]
    have e1 : p12_vPoly ((n : ℝ) - 1) ((m : ℤ) - 1) = sphericalChebV ((n : ℝ) - 1) (m - 1) := by
      unfold p12_vPoly; rw [if_pos (by omega)]; congr 1; omega
    rw [e1]
    by_cases h2 : 2 ≤ m
    · have e2 : p12_vPoly ((n : ℝ) - 1) ((m : ℤ) - 2) = sphericalChebV ((n : ℝ) - 1) (m - 2) := by
        unfold p12_vPoly; rw [if_pos (by omega)]; congr 1; omega
      rw [e2, if_pos h2]
      by_cases h3 : 3 ≤ m
      · have e3 : p12_vPoly ((n : ℝ) - 1) ((m : ℤ) - 3) =
            sphericalChebV ((n : ℝ) - 1) (m - 3) := by
          unfold p12_vPoly; rw [if_pos (by omega)]; congr 1; omega
        rw [e3, if_pos h3]; abel
      · have e3 : p12_vPoly ((n : ℝ) - 1) ((m : ℤ) - 3) = 0 := by
          unfold p12_vPoly; rw [if_neg (by omega)]
        rw [e3, if_neg h3]; simp; abel
    · have e2 : p12_vPoly ((n : ℝ) - 1) ((m : ℤ) - 2) = 0 := by
        unfold p12_vPoly; rw [if_neg (by omega)]
      have e3 : p12_vPoly ((n : ℝ) - 1) ((m : ℤ) - 3) = 0 := by
        unfold p12_vPoly; rw [if_neg (by omega)]
      have h3 : ¬ 3 ≤ m := by omega
      rw [e2, e3, if_neg h2, if_neg h3]; simp
  · intro k hk hn _ hgirth
    exact p12_girth_consequences G n k hk hn hreg hgirth hproj

section

open Finset Matrix Polynomial

private noncomputable def p12_l2 {α : Type*} [Fintype α] (v : α → ℝ) : ℝ :=
  Real.sqrt (∑ x : α, v x ^ 2)

private lemma p12_l2_nonneg {α : Type*} [Fintype α] (v : α → ℝ) : 0 ≤ p12_l2 v :=
  Real.sqrt_nonneg _

private lemma p12_l2_sq {α : Type*} [Fintype α] (v : α → ℝ) :
    p12_l2 v ^ 2 = ∑ x : α, v x ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

private lemma p12_l2_add {α : Type*} [Fintype α] (u v : α → ℝ) :
    p12_l2 (u + v) ≤ p12_l2 u + p12_l2 v := by
  have hcs : ∑ x : α, u x * v x ≤ p12_l2 u * p12_l2 v := by
    calc ∑ x : α, u x * v x
        ≤ ∑ x : α, |u x| * |v x| :=
          Finset.sum_le_sum (fun x _ => by rw [← abs_mul]; exact le_abs_self _)
      _ ≤ Real.sqrt (∑ x : α, |u x| ^ 2) * Real.sqrt (∑ x : α, |v x| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => |u x|) (fun x => |v x|)
      _ = p12_l2 u * p12_l2 v := by simp [p12_l2, sq_abs]
  have hnn : 0 ≤ p12_l2 u + p12_l2 v := add_nonneg (p12_l2_nonneg u) (p12_l2_nonneg v)
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have hexp : ∑ x : α, (u x + v x) ^ 2 =
      (∑ x : α, u x ^ 2) + (∑ x : α, v x ^ 2) + 2 * ∑ x : α, u x * v x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  change ∑ x : α, (u x + v x) ^ 2 ≤ (p12_l2 u + p12_l2 v) ^ 2
  nlinarith [p12_l2_sq u, p12_l2_sq v, hcs]

private lemma p12_l2_neg {α : Type*} [Fintype α] (u : α → ℝ) : p12_l2 (-u) = p12_l2 u := by
  simp [p12_l2]

private lemma p12_l2_sub {α : Type*} [Fintype α] (u v : α → ℝ) :
    p12_l2 (u - v) ≤ p12_l2 u + p12_l2 v := by
  simpa [sub_eq_add_neg, p12_l2_neg] using p12_l2_add u (-v)

private lemma p12_l2_smul {α : Type*} [Fintype α] (c : ℝ) (u : α → ℝ) :
    p12_l2 (c • u) = |c| * p12_l2 u := by
  unfold p12_l2
  have : (∑ x : α, (c * u x) ^ 2) = c ^ 2 * ∑ x : α, u x ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp only [Pi.smul_apply, smul_eq_mul, this]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma p12_dot_abs_le {α : Type*} [Fintype α] (u v : α → ℝ) :
    |∑ x : α, u x * v x| ≤ p12_l2 u * p12_l2 v := by
  calc |∑ x : α, u x * v x|
      ≤ ∑ x : α, |u x * v x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, |u x| * |v x| := Finset.sum_congr rfl (fun _ _ => abs_mul _ _)
    _ ≤ Real.sqrt (∑ x : α, |u x| ^ 2) * Real.sqrt (∑ x : α, |v x| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => |u x|) (fun x => |v x|)
    _ = p12_l2 u * p12_l2 v := by simp [p12_l2, sq_abs]

private lemma p12_radius_props {q Λ : ℝ} (hq : 0 ≤ q) (hΛ : 2 * Real.sqrt q ≤ Λ) :
    let ρ := hashimotoRadius q Λ
    Real.sqrt q ≤ ρ ∧ ρ ≤ Λ ∧ (Λ = 2 * Real.sqrt q → ρ = Real.sqrt q) := by
  intro ρ
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
  have hsnn : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hdisc : 0 ≤ Λ ^ 2 - 4 * q := by nlinarith
  have hdnn : 0 ≤ Real.sqrt (Λ ^ 2 - 4 * q) := Real.sqrt_nonneg _
  have hΛnn : 0 ≤ Λ := by linarith
  have hdle : Real.sqrt (Λ ^ 2 - 4 * q) ≤ Λ := by
    have hle : Λ ^ 2 - 4 * q ≤ Λ ^ 2 := sub_le_self _ (mul_nonneg (by norm_num) hq)
    exact le_trans (Real.sqrt_le_sqrt hle) (le_of_eq (Real.sqrt_sq hΛnn))
  refine ⟨by unfold ρ hashimotoRadius; linarith,
    by unfold ρ hashimotoRadius; linarith, ?_⟩
  intro heq
  unfold ρ hashimotoRadius
  have hz : Λ ^ 2 - 4 * q = 0 := by rw [heq]; nlinarith
  rw [hz, Real.sqrt_zero, heq]; ring

private lemma p12_chebU_eval_bound {q Λ lam : ℝ} (hq : 0 ≤ q) (hΛ : 2 * Real.sqrt q ≤ Λ)
    (hlam : |lam| ≤ Λ) (r : ℕ) :
    |(sphericalChebU q r).eval lam| ≤ ((r : ℝ) + 1) * hashimotoRadius q Λ ^ r := by
  have hsum : ∀ (α β : ℂ), α * β = (q : ℂ) → ∀ m : ℕ,
      eval₂ (algebraMap ℝ ℂ) (α + β) (sphericalChebU q m) =
        ∑ j ∈ range (m + 1), α ^ j * β ^ (m - j) := by
    intro α β hαβ m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _ | _ | m
      · simp [sphericalChebU]
      · simp [sphericalChebU, Finset.sum_range_succ, add_comm]
      · have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        have hstep : eval₂ (algebraMap ℝ ℂ) (α + β) (sphericalChebU q (m + 2)) =
            (α + β) * eval₂ (algebraMap ℝ ℂ) (α + β) (sphericalChebU q (m + 1)) -
              (q : ℂ) * eval₂ (algebraMap ℝ ℂ) (α + β) (sphericalChebU q m) := by
          simp [sphericalChebU]
        rw [hstep, ih1, ih0, ← hαβ]
        have hA : α * ∑ j ∈ range (m + 2), α ^ j * β ^ (m + 1 - j) =
            ∑ j ∈ range (m + 2), α ^ (j + 1) * β ^ (m + 2 - (j + 1)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by simp [pow_succ']; ring)
        have hB : β * ∑ j ∈ range (m + 2), α ^ j * β ^ (m + 1 - j) =
            β ^ (m + 2) + (α * β) * ∑ j ∈ range (m + 1), α ^ j * β ^ (m - j) := by
          rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.mul_sum]
          simp only [pow_zero, one_mul, Nat.sub_zero]
          have h1 : β * β ^ (m + 1) = β ^ (m + 2) := (pow_succ' β (m + 1)).symm
          have h2 : ∑ j ∈ range (m + 1), β * (α ^ (j + 1) * β ^ (m + 1 - (j + 1))) =
              ∑ j ∈ range (m + 1), α * β * (α ^ j * β ^ (m - j)) :=
            Finset.sum_congr rfl (fun j _ => by
              have hsub : m + 1 - (j + 1) = m - j := by omega
              rw [hsub, pow_succ]; ring)
          rw [h1, h2, add_comm]
        rw [add_mul, hA, hB, Finset.sum_range_succ' _ (m + 2)]
        simp only [pow_zero, one_mul, Nat.sub_zero]
        ring
  set ρ := hashimotoRadius q Λ
  have hρ_le := (p12_radius_props hq hΛ).1
  have hρ_nn : 0 ≤ ρ := le_trans (Real.sqrt_nonneg q) hρ_le
  have hroots : ∃ α β : ℂ, α + β = (lam : ℂ) ∧ α * β = (q : ℂ) ∧ ‖α‖ ≤ ρ ∧ ‖β‖ ≤ ρ := by
    by_cases hmid : |lam| ≤ 2 * Real.sqrt q
    · have hdisc : 0 ≤ 4 * q - lam ^ 2 := by
        have h1 : |lam| ^ 2 ≤ (2 * Real.sqrt q) ^ 2 := pow_le_pow_left₀ (abs_nonneg lam) hmid 2
        rw [sq_abs, mul_pow, Real.sq_sqrt hq] at h1; linarith
      set s := Real.sqrt (4 * q - lam ^ 2)
      refine ⟨⟨lam / 2, s / 2⟩, ⟨lam / 2, -(s / 2)⟩, ?_, ?_, ?_, ?_⟩
      · apply Complex.ext <;> simp
      · apply Complex.ext
        · simp only [Complex.mul_re, Complex.ofReal_re]
          nlinarith [Real.sq_sqrt hdisc]
        · simp [Complex.mul_im]; ring
      · have hnsq : ‖(⟨lam / 2, s / 2⟩ : ℂ)‖ ^ 2 = q := by
          rw [Complex.sq_norm, Complex.normSq_mk]
          nlinarith [Real.sq_sqrt hdisc]
        have hn : ‖(⟨lam / 2, s / 2⟩ : ℂ)‖ = Real.sqrt q := by
          rw [← hnsq, Real.sqrt_sq (norm_nonneg _)]
        linarith
      · have hnsq : ‖(⟨lam / 2, -(s / 2)⟩ : ℂ)‖ ^ 2 = q := by
          rw [Complex.sq_norm, Complex.normSq_mk]
          nlinarith [Real.sq_sqrt hdisc]
        have hn : ‖(⟨lam / 2, -(s / 2)⟩ : ℂ)‖ = Real.sqrt q := by
          rw [← hnsq, Real.sqrt_sq (norm_nonneg _)]
        linarith
    · push Not at hmid
      have hdisc : 0 ≤ lam ^ 2 - 4 * q := by
        have : (2 * Real.sqrt q) ^ 2 ≤ |lam| ^ 2 :=
          pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg q]) (le_of_lt hmid) 2
        rw [sq_abs] at this
        nlinarith [Real.sq_sqrt hq]
      set s := Real.sqrt (lam ^ 2 - 4 * q)
      have hsle : s ≤ Real.sqrt (Λ ^ 2 - 4 * q) := by
        refine Real.sqrt_le_sqrt ?_
        have : |lam| ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (abs_nonneg lam) hlam 2
        rw [sq_abs] at this; linarith
      set a : ℝ := (|lam| + s) / 2
      set b : ℝ := (|lam| - s) / 2
      have hab : a * b = q := by
        have hss : s ^ 2 = lam ^ 2 - 4 * q := Real.sq_sqrt hdisc
        have hal2 : |lam| ^ 2 = lam ^ 2 := sq_abs lam
        simp only [a, b]; nlinarith
      have hann : 0 ≤ a := by
        simp only [a]; linarith [abs_nonneg lam, Real.sqrt_nonneg (lam ^ 2 - 4 * q)]
      have hbnn : 0 ≤ b := by
        have : s ≤ |lam| := by
          rw [← Real.sqrt_sq (abs_nonneg lam), sq_abs]
          exact Real.sqrt_le_sqrt (by linarith)
        simp only [b]; linarith
      have hale : a ≤ ρ := by
        simp only [a, ρ, hashimotoRadius]; linarith
      have hble : b ≤ ρ := by
        have : b ≤ a := by simp only [a, b]; linarith [Real.sqrt_nonneg (lam ^ 2 - 4 * q)]
        linarith
      by_cases hlp : 0 ≤ lam
      · have hal : |lam| = lam := abs_of_nonneg hlp
        refine ⟨(a : ℂ), (b : ℂ), ?_, ?_, ?_, ?_⟩
        · exact_mod_cast (show a + b = lam by simp [a, b, hal]; ring)
        · exact_mod_cast hab
        · simpa [Complex.norm_real, abs_of_nonneg hann] using hale
        · simpa [Complex.norm_real, abs_of_nonneg hbnn] using hble
      · have hal : |lam| = -lam := abs_of_neg (lt_of_not_ge hlp)
        refine ⟨((-a : ℝ) : ℂ), ((-b : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
        · exact_mod_cast (show -a + -b = lam by simp [a, b, hal]; ring)
        · exact_mod_cast (show (-a) * (-b) = q by linarith [hab])
        · simpa [Complex.norm_real, abs_neg, abs_of_nonneg hann] using hale
        · simpa [Complex.norm_real, abs_neg, abs_of_nonneg hbnn] using hble
  rcases hroots with ⟨α, β, hαβs, hαβp, hα, hβ⟩
  have hev : (((sphericalChebU q r).eval lam : ℝ) : ℂ) =
      eval₂ (algebraMap ℝ ℂ) (α + β) (sphericalChebU q r) := by
    rw [hαβs]
    simpa using Polynomial.hom_eval₂ (sphericalChebU q r) (RingHom.id ℝ)
      (algebraMap ℝ ℂ) lam
  have hnrm : |(sphericalChebU q r).eval lam| =
      ‖eval₂ (algebraMap ℝ ℂ) (α + β) (sphericalChebU q r)‖ := by
    rw [← hev, Complex.norm_real, Real.norm_eq_abs]
  rw [hnrm, hsum α β hαβp r]
  calc ‖∑ j ∈ range (r + 1), α ^ j * β ^ (r - j)‖
      ≤ ∑ j ∈ range (r + 1), ‖α ^ j * β ^ (r - j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range (r + 1), ρ ^ r := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [mem_range] at hj
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖α‖ ^ j * ‖β‖ ^ (r - j)
            ≤ ρ ^ j * ρ ^ (r - j) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα j)
                (pow_le_pow_left₀ (norm_nonneg _) hβ (r - j))
                (pow_nonneg (norm_nonneg _) _) (pow_nonneg hρ_nn _)
          _ = ρ ^ r := by rw [← pow_add, show j + (r - j) = r by omega]
    _ = ((r : ℝ) + 1) * ρ ^ r := by simp [Nat.cast_add]

private lemma p12_chebV_eval_bound {q Λ lam : ℝ} (hq : 2 ≤ q) (hΛ : 2 * Real.sqrt q ≤ Λ)
    (hlam : |lam| ≤ Λ) (r : ℕ) :
    |(sphericalChebV q r).eval lam| ≤ 2 * ((r : ℝ) + 1) * hashimotoRadius q Λ ^ r := by
  set ρ := hashimotoRadius q Λ
  have hq0 : 0 ≤ q := by linarith
  have hρ_sq : 2 ≤ ρ ^ 2 := by
    have h1 := (p12_radius_props hq0 hΛ).1
    have := pow_le_pow_left₀ (Real.sqrt_nonneg q) h1 2
    nlinarith [Real.sq_sqrt hq0]
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith))
    (p12_radius_props hq0 hΛ).1
  have hgeom : ∀ m : ℕ, ∑ j ∈ range (m + 1), ((1 : ℝ) / 2) ^ j ≤ 2 := by
    intro m
    have hid : ∀ t : ℕ, ∑ j ∈ range (t + 1), ((1 : ℝ) / 2) ^ j =
        2 - ((1 : ℝ) / 2) ^ t := by
      intro t
      induction t with
      | zero => simp; norm_num
      | succ t ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hid m]
    linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) m]
  unfold sphericalChebV
  have heval_s : (∑ j ∈ range (r / 2 + 1), sphericalChebU q (r - 2 * j)).eval lam =
      ∑ j ∈ range (r / 2 + 1), (sphericalChebU q (r - 2 * j)).eval lam := by
    simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom lam) _ _
  rw [heval_s]
  calc |∑ j ∈ range (r / 2 + 1), (sphericalChebU q (r - 2 * j)).eval lam|
      ≤ ∑ j ∈ range (r / 2 + 1), |(sphericalChebU q (r - 2 * j)).eval lam| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (r / 2 + 1), (((r : ℝ) + 1) * ρ ^ r * ((1 : ℝ) / 2) ^ j) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [mem_range] at hj
        have hu := p12_chebU_eval_bound hq0 hΛ hlam (r - 2 * j)
        have hc : ((r - 2 * j : ℕ) : ℝ) + 1 ≤ (r : ℝ) + 1 := by
          have : (r - 2 * j : ℕ) ≤ r := Nat.sub_le _ _
          have hc' : ((r - 2 * j : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr this
          linarith
        have hp : ρ ^ (r - 2 * j) ≤ ρ ^ r * ((1 : ℝ) / 2) ^ j := by
          have h2j : 2 ^ j ≤ (ρ ^ 2) ^ j := pow_le_pow_left₀ (by norm_num) hρ_sq j
          have hmul : ρ ^ (r - 2 * j) * (ρ ^ 2) ^ j = ρ ^ r := by
            rw [← pow_mul, ← pow_add, show r - 2 * j + 2 * j = r by omega]
          have h2p : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos (by norm_num) j
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ h2p, ← hmul]
          exact mul_le_mul_of_nonneg_left h2j (pow_nonneg (le_of_lt hρ_pos) _)
        calc |(sphericalChebU q (r - 2 * j)).eval lam|
            ≤ (((r - 2 * j : ℕ) : ℝ) + 1) * ρ ^ (r - 2 * j) := hu
          _ ≤ ((r : ℝ) + 1) * (ρ ^ r * ((1 : ℝ) / 2) ^ j) :=
              mul_le_mul hc hp (pow_nonneg (le_of_lt hρ_pos) _)
                (by linarith [Nat.cast_nonneg (α := ℝ) r])
          _ = ((r : ℝ) + 1) * ρ ^ r * ((1 : ℝ) / 2) ^ j := by ring
    _ = ((r : ℝ) + 1) * ρ ^ r * ∑ j ∈ range (r / 2 + 1), ((1 : ℝ) / 2) ^ j := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * ((r : ℝ) + 1) * ρ ^ r := by
        have hg := hgeom (r / 2)
        have hnn : 0 ≤ ((r : ℝ) + 1) * ρ ^ r :=
          mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r]) (pow_nonneg (le_of_lt hρ_pos) r)
        nlinarith

private lemma p12_chebB_eval_bound {n Λ lam : ℝ} (hn : 3 ≤ n) (hΛ : 2 * Real.sqrt (n - 1) ≤ Λ)
    (hlam : |lam| ≤ Λ) (k : ℕ) (hk : 1 ≤ k) :
    |(sphericalChebB n k).eval lam| ≤
      2 * ((k : ℝ) + 1) * hashimotoRadius (n - 1) Λ ^ k := by
  set q := n - 1
  set ρ := hashimotoRadius q Λ
  have hq0 : 0 ≤ q := by linarith
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith))
    (p12_radius_props hq0 hΛ).1
  rcases eq_or_ne k 1 with rfl | hk1
  · have hu := p12_chebU_eval_bound hq0 hΛ hlam 1
    have hb : (sphericalChebB n 1).eval lam = (sphericalChebU q 1).eval lam := by
      simp [sphericalChebB, sphericalChebU]
    rw [hb]
    nlinarith [pow_nonneg (le_of_lt hρ_pos) 1]
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 2 := ⟨k - 2, by omega⟩
    rw [p12_chebB_eq_sub n r, eval_sub]
    have hu1 := p12_chebU_eval_bound hq0 hΛ hlam (r + 2)
    have hu0 := p12_chebU_eval_bound hq0 hΛ hlam r
    have hρ2 : 1 ≤ ρ ^ 2 := by
      have h1 := (p12_radius_props hq0 hΛ).1
      have := pow_le_pow_left₀ (Real.sqrt_nonneg q) h1 2
      nlinarith [Real.sq_sqrt hq0]
    have hpow : ρ ^ r ≤ ρ ^ (r + 2) := by
      rw [pow_add]
      exact le_mul_of_one_le_right (pow_nonneg (le_of_lt hρ_pos) r) hρ2
    have htri : |(sphericalChebU q (r + 2)).eval lam - (sphericalChebU q r).eval lam| ≤
        |(sphericalChebU q (r + 2)).eval lam| + |(sphericalChebU q r).eval lam| :=
      abs_sub _ _
    have hc : (r : ℝ) + 1 ≤ ((r + 2 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have h0' : ((r : ℝ) + 1) * ρ ^ r ≤ (((r + 2 : ℕ) : ℝ) + 1) * ρ ^ (r + 2) :=
      mul_le_mul hc hpow (pow_nonneg (le_of_lt hρ_pos) r)
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r])
    linarith

open scoped Classical in
private lemma p12_poly_opnorm_perp {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (n : ℕ) (Λ : ℝ) (hreg : G.IsRegularOfDegree n)
    (hΛ0 : 0 ≤ Λ) (hspec : HasSpectralBound G Λ)
    (P : Polynomial ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hP : ∀ lam : ℝ, |lam| ≤ Λ → |P.eval lam| ≤ M)
    (v : V → ℝ) (hv : ∑ x : V, v x = 0) :
    p12_l2 ((aeval (graphAdjMatrix G) P).mulVec v) ≤ M * p12_l2 v := by
  set N : ℝ := (Fintype.card V : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let A := graphAdjMatrix G
  let A₀ : Matrix V V ℝ := A - ((n : ℝ) / N) • Matrix.of (fun _ _ => (1 : ℝ))
  have hAsym : A.IsHermitian := by
    ext x y
    simp [A, graphAdjMatrix, SimpleGraph.adj_comm]
  have hA0sym : A₀.IsHermitian := by
    ext x y
    simp [A₀, A, graphAdjMatrix, SimpleGraph.adj_comm]
  have hA_row : ∀ x : V, ∑ y : V, A x y = (n : ℝ) := by
    intro x
    simp [A, graphAdjMatrix, Finset.sum_boole, ← hreg x,
      SimpleGraph.degree, SimpleGraph.neighborFinset]
  have hA_perp : ∀ u : V → ℝ, ∑ x : V, u x = 0 → ∑ x : V, (A.mulVec u) x = 0 := by
    intro u hu
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    have : ∑ y : V, ∑ x : V, A x y * u y = ∑ y : V, (∑ x : V, A y x) * u y :=
      Finset.sum_congr rfl (fun y _ => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun x _ => by simp [A, graphAdjMatrix, SimpleGraph.adj_comm]))
    rw [this]
    simp_rw [hA_row, ← Finset.mul_sum, hu, mul_zero]
  let Jv : Matrix V V ℝ := fun _ _ => 1
  have hA0_def : A₀ = A - ((n : ℝ) / N) • Jv := rfl
  have hA0_eq : ∀ u : V → ℝ, ∑ x : V, u x = 0 → A₀.mulVec u = A.mulVec u := by
    intro u hu; ext x
    have hz : Jv.mulVec u x = 0 := by simpa [Jv, mulVec, dotProduct] using hu
    rw [hA0_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, hz,
      smul_zero, sub_zero]
  have hA0_ones : A₀.mulVec (fun _ => (1 : ℝ)) = 0 := by
    ext x
    have h1 : A.mulVec (fun _ => (1 : ℝ)) x = (n : ℝ) := by
      simpa [mulVec, dotProduct] using hA_row x
    have h2 : Jv.mulVec (fun _ => (1 : ℝ)) x = N := by simp [Jv, mulVec, dotProduct, N]
    rw [hA0_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, h1, h2,
      smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hNpos), sub_self, Pi.zero_apply]
  have hA0_quad : ∀ w : V → ℝ,
      |∑ x : V, w x * (A₀.mulVec w) x| ≤ Λ * ∑ x : V, w x ^ 2 := by
    intro w
    set c : ℝ := (∑ x : V, w x) / N
    let u : V → ℝ := fun x => w x - c
    have hu0 : ∑ x : V, u x = 0 := by
      simp [u, Finset.sum_sub_distrib, c, N, mul_div_cancel₀ _ (ne_of_gt hNpos)]
    have hw_eq : w = u + c • (fun _ : V => (1 : ℝ)) := by ext x; simp [u]
    have hmv : A₀.mulVec w = A.mulVec u := by
      rw [hw_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hA0_ones, smul_zero, add_zero, hA0_eq u hu0]
    have hdot : ∑ x : V, w x * (A₀.mulVec w) x = ∑ x : V, u x * (A.mulVec u) x := by
      rw [hmv]
      have : ∑ x : V, w x * (A.mulVec u) x =
          (∑ x : V, u x * (A.mulVec u) x) + c * ∑ x : V, (A.mulVec u) x := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun x _ => by simp [u]; ring)
      rw [this, hA_perp u hu0, mul_zero, add_zero]
    have hnorm : ∑ x : V, u x ^ 2 ≤ ∑ x : V, w x ^ 2 := by
      have : ∑ x : V, w x ^ 2 = (∑ x : V, u x ^ 2) + N * c ^ 2 + 2 * c * ∑ x : V, u x := by
        have h1 : N * c ^ 2 = ∑ _x : V, c ^ 2 := by simp [N]
        rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun x _ => by simp [u]; ring)
      rw [this, hu0, mul_zero, add_zero]
      nlinarith [sq_nonneg c]
    rw [hdot]
    exact le_trans (hspec u hu0) (mul_le_mul_of_nonneg_left hnorm hΛ0)
  have hpoly_eq : ∀ Q : Polynomial ℝ, (aeval A Q).mulVec v = (aeval A₀ Q).mulVec v := by
    intro Q
    have hpow : ∀ r : ℕ, (A ^ r).mulVec v = (A₀ ^ r).mulVec v ∧
        ∑ x : V, ((A ^ r).mulVec v) x = 0 := by
      intro r
      induction r with
      | zero => simp [hv]
      | succ r ih =>
        refine ⟨?_, ?_⟩
        · rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← ih.1,
            hA0_eq _ ih.2]
        · rw [pow_succ', ← Matrix.mulVec_mulVec]
          exact hA_perp _ ih.2
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Matrix.add_mulVec, Matrix.add_mulVec, hp, hq]
    | monomial r a =>
      simp [aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mulVec, (hpow r).1]
  rw [hpoly_eq P]
  let b := hA0sym.eigenvectorBasis
  let ev := hA0sym.eigenvalues
  have heig_le : ∀ i : V, |ev i| ≤ Λ := by
    intro i
    have hmv : A₀.mulVec (b i).ofLp = ev i • (b i).ofLp :=
      hA0sym.mulVec_eigenvectorBasis i
    have hbi_sq : ∑ x : V, (b i).ofLp x ^ 2 = 1 := by
      have hn : ‖b i‖ = 1 := b.orthonormal.1 i
      have := congrArg (· ^ 2) hn
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at this
      simpa using this
    have hq := hA0_quad (b i).ofLp
    have hsum : ∑ x : V, (b i).ofLp x * (A₀.mulVec (b i).ofLp) x = ev i := by
      rw [hmv]
      have : ∑ x : V, (b i).ofLp x * (ev i * (b i).ofLp x) =
          ev i * ∑ x : V, (b i).ofLp x ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      simp [this, hbi_sq]
    rw [hsum, hbi_sq, mul_one] at hq
    exact hq
  have hP_eig : ∀ (Q : Polynomial ℝ) (i : V),
      (aeval A₀ Q).mulVec (b i).ofLp = (Q.eval (ev i)) • (b i).ofLp := by
    intro Q i
    have hpow : ∀ r : ℕ, (A₀ ^ r).mulVec (b i).ofLp = (ev i ^ r) • (b i).ofLp := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
          hA0sym.mulVec_eigenvectorBasis, smul_smul, pow_succ]
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
    | monomial r a =>
      simp [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mulVec, hpow r, smul_smul]
  let vE : EuclideanSpace ℝ V := WithLp.toLp 2 v
  let c : V → ℝ := fun i => b.repr vE i
  have hv_sum : vE = ∑ i : V, c i • b i := (b.sum_repr vE).symm
  have hv_ofLp : v = ∑ i : V, c i • (b i).ofLp := by
    ext x
    have := congrArg (fun u : EuclideanSpace ℝ V => u.ofLp x) hv_sum
    simpa [vE] using this
  have hPv : (aeval A₀ P).mulVec v = ∑ i : V, (c i * P.eval (ev i)) • (b i).ofLp := by
    conv_lhs => rw [hv_ofLp]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.mulVec_smul, hP_eig P i, smul_smul]
  let wE : EuclideanSpace ℝ V := ∑ i : V, (c i * P.eval (ev i)) • b i
  have hw_nrm : p12_l2 ((aeval A₀ P).mulVec v) = ‖wE‖ := by
    rw [EuclideanSpace.norm_eq, hPv]
    unfold p12_l2
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp [wE]
  have hv_nrm : p12_l2 v = ‖vE‖ := by
    rw [EuclideanSpace.norm_eq]
    unfold p12_l2
    congr 1
    exact Finset.sum_congr rfl (fun x _ => by simp [vE])
  have hparseval : ∀ a : V → ℝ, ‖∑ i : V, a i • b i‖ ^ 2 = ∑ i : V, a i ^ 2 := by
    intro a
    have hrepr : b.repr (∑ i : V, a i • b i) = WithLp.toLp 2 a := by
      ext i; simp [map_sum, map_smul, OrthonormalBasis.repr_self, Pi.single_apply]
    rw [← b.repr.norm_map, hrepr, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    exact Finset.sum_congr rfl (fun i _ => by simp)
  rw [hw_nrm, hv_nrm]
  have hsq_le : ‖wE‖ ^ 2 ≤ (M * ‖vE‖) ^ 2 := by
    rw [hparseval (fun i => c i * P.eval (ev i)), mul_pow, hv_sum, hparseval c, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hpi : P.eval (ev i) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (P.eval (ev i)), ← sq_abs M, abs_of_nonneg hM0]
      exact pow_le_pow_left₀ (abs_nonneg _) (hP (ev i) (heig_le i)) 2
    calc (c i * P.eval (ev i)) ^ 2 = P.eval (ev i) ^ 2 * c i ^ 2 := by ring
      _ ≤ M ^ 2 * c i ^ 2 := mul_le_mul_of_nonneg_right hpi (sq_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg wE), ← Real.sqrt_sq (mul_nonneg hM0 (norm_nonneg vE))]
  exact Real.sqrt_le_sqrt hsq_le

private lemma p12_incidence_l2 {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (n : ℝ) (hn0 : 0 ≤ n) (M : Matrix E V ℝ)
    (hMM : M.transpose * M = n • (1 : Matrix V V ℝ)) :
    (∀ u : V → ℝ, p12_l2 (M.mulVec u) = Real.sqrt n * p12_l2 u) ∧
    (∀ w : E → ℝ, p12_l2 (M.transpose.mulVec w) ≤ Real.sqrt n * p12_l2 w) := by
  have h1 : ∀ u : V → ℝ, p12_l2 (M.mulVec u) = Real.sqrt n * p12_l2 u := by
    intro u
    have hsq : ∑ e : E, (M.mulVec u e) ^ 2 = n * ∑ x : V, u x ^ 2 := by
      calc ∑ e : E, (M.mulVec u e) ^ 2
          = dotProduct (M.mulVec u) (M.mulVec u) := by simp [dotProduct, sq]
        _ = dotProduct u ((M.transpose * M).mulVec u) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec,
              dotProduct_comm]
        _ = n * ∑ x : V, u x ^ 2 := by
            simp [hMM, Matrix.smul_mulVec, dotProduct, Finset.mul_sum, sq, mul_left_comm]
    unfold p12_l2
    rw [hsq, Real.sqrt_mul hn0]
  refine ⟨h1, fun w => ?_⟩
  set z := M.transpose.mulVec w
  by_cases hz : p12_l2 z = 0
  · rw [hz]; exact mul_nonneg (Real.sqrt_nonneg n) (p12_l2_nonneg w)
  · have hzpos : 0 < p12_l2 z := lt_of_le_of_ne (p12_l2_nonneg z) (Ne.symm hz)
    have hdot : p12_l2 z ^ 2 = ∑ e : E, w e * (M.mulVec z e) := by
      rw [p12_l2_sq]
      calc ∑ x : V, z x ^ 2 = dotProduct z z := by simp [dotProduct, sq]
        _ = dotProduct w (M.mulVec z) := by
            change dotProduct (M.transpose.mulVec w) z = dotProduct w (M.mulVec z)
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              Matrix.transpose_transpose, dotProduct_comm]
        _ = ∑ e : E, w e * (M.mulVec z e) := rfl
    have hle : p12_l2 z ^ 2 ≤ p12_l2 w * (Real.sqrt n * p12_l2 z) := by
      rw [hdot, ← h1 z]
      exact le_trans (le_abs_self _) (p12_dot_abs_le w (M.mulVec z))
    nlinarith

open scoped Classical in
private lemma p12_dirEdge_card {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hreg : G.IsRegularOfDegree n) :
    Fintype.card (DirEdge G) = n * Fintype.card V := by
  have hrel := (p12_simple_relations G n hreg).2.1
  have htr := congrArg Matrix.trace hrel
  rw [trace_smul, trace_one, smul_eq_mul] at htr
  have htl : ((tailMatrix G).transpose * tailMatrix G).trace = (Fintype.card (DirEdge G) : ℝ) := by
    rw [trace_mul_comm]
    simp [Matrix.trace, Matrix.diag, mul_apply, tailMatrix, transpose_apply]
  rw [htl] at htr
  exact_mod_cast htr

open scoped Classical in
private lemma p12_hashimoto_opnorm_perp {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (n : ℕ) (Λ : ℝ) (hn : 3 ≤ n) (hreg : G.IsRegularOfDegree n)
    (hΛ : 2 * Real.sqrt ((n : ℝ) - 1) ≤ Λ) (hspec : HasSpectralBound G Λ)
    (k : ℕ) (hk : 1 ≤ k) (w : DirEdge G → ℝ) (hw : ∑ e : DirEdge G, w e = 0) :
    p12_l2 ((hashimotoMatrix G ^ (k - 1)).mulVec w) ≤
      11 * (k : ℝ) * hashimotoRadius ((n : ℝ) - 1) Λ ^ k * p12_l2 w := by
  set q : ℝ := (n : ℝ) - 1
  set ρ : ℝ := hashimotoRadius q Λ
  have hnq : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hq2 : 2 ≤ q := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hρ_ge : Real.sqrt q ≤ ρ := (p12_radius_props hq0 hΛ).1
  have hρ_sq : q ≤ ρ ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg q) hρ_ge 2
    nlinarith [Real.sq_sqrt hq0]
  have hρ_ge1 : 1 ≤ ρ := by
    have : (1 : ℝ) ≤ Real.sqrt q := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hρ_pos : 0 < ρ := by linarith
  have hΛ0 : 0 ≤ Λ := le_trans (mul_nonneg (by norm_num) (Real.sqrt_nonneg q)) hΛ
  rcases eq_or_ne k 1 with rfl | hk1
  · simp only [Nat.sub_self, pow_zero, one_mulVec, Nat.cast_one, mul_one, pow_one]
    have : (1 : ℝ) ≤ 11 * ρ := by linarith
    exact le_trans (by simp) (mul_le_mul_of_nonneg_right this (p12_l2_nonneg w))
  · set m : ℕ := k - 1
    have hm1 : 1 ≤ m := by omega
    rcases p12_simple_relations G n hreg with
      ⟨hH, hTT, hSS, hTS, _, hJT, hJS, hJ2, hJsym⟩
    have h5 := p12_abstract_five_term (n : ℝ) (graphAdjMatrix G) (tailMatrix G) (headMatrix G)
      (revMatrix G) (hashimotoMatrix G) hH hTT hSS hTS hJT hJS hJ2 hJsym m hm1
    have hTw0 : ∑ x : V, ((tailMatrix G).transpose.mulVec w) x = 0 := by
      simp only [mulVec, dotProduct, transpose_apply, tailMatrix]
      rw [Finset.sum_comm]
      simpa using hw
    have hSw0 : ∑ x : V, ((headMatrix G).transpose.mulVec w) x = 0 := by
      simp only [mulVec, dotProduct, transpose_apply, headMatrix]
      rw [Finset.sum_comm]
      simpa using hw
    have hn0 : 0 ≤ (n : ℝ) := by linarith
    rcases p12_incidence_l2 (n : ℝ) hn0 (tailMatrix G) hTT with ⟨hTl, hTtl⟩
    rcases p12_incidence_l2 (n : ℝ) hn0 (headMatrix G) hSS with ⟨hSl, hStl⟩
    have hterm : ∀ (X₁ X₂ : Matrix (DirEdge G) V ℝ) (r : ℤ),
        (∀ u, p12_l2 (X₁.mulVec u) = Real.sqrt (n : ℝ) * p12_l2 u) →
        (∀ z, p12_l2 (X₂.transpose.mulVec z) ≤ Real.sqrt (n : ℝ) * p12_l2 z) →
        ∑ x : V, (X₂.transpose.mulVec w) x = 0 →
        r < (m : ℤ) →
        p12_l2 ((X₁ * aeval (graphAdjMatrix G) (p12_vPoly q r) * X₂.transpose).mulVec w) ≤
          (if 0 ≤ r then (n : ℝ) * (2 * ((r.toNat : ℝ) + 1) * ρ ^ r.toNat) else 0) * p12_l2 w := by
      intro X₁ X₂ r hX1 hX2 hX2w _
      unfold p12_vPoly
      by_cases hr : 0 ≤ r
      · simp only [if_pos hr]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hX1, ← Matrix.mulVec_mulVec]
        set M : ℝ := 2 * ((r.toNat : ℝ) + 1) * ρ ^ r.toNat
        have hM0 : 0 ≤ M := mul_nonneg
          (by linarith [Nat.cast_nonneg (α := ℝ) r.toNat]) (pow_nonneg (le_of_lt hρ_pos) _)
        have hop := p12_poly_opnorm_perp G n Λ hreg hΛ0 hspec (sphericalChebV q r.toNat) M hM0
          (fun lam hlam => p12_chebV_eval_bound hq2 hΛ hlam r.toNat) _ hX2w
        have hw2 := hX2 w
        calc Real.sqrt (n : ℝ) *
              p12_l2 ((aeval (graphAdjMatrix G) (sphericalChebV q r.toNat)).mulVec
                (X₂.transpose.mulVec w))
            ≤ Real.sqrt (n : ℝ) * (M * p12_l2 (X₂.transpose.mulVec w)) :=
              mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _)
          _ ≤ Real.sqrt (n : ℝ) * (M * (Real.sqrt (n : ℝ) * p12_l2 w)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw2 hM0) (Real.sqrt_nonneg _)
          _ = (n : ℝ) * M * p12_l2 w := by
              calc Real.sqrt (n : ℝ) * (M * (Real.sqrt (n : ℝ) * p12_l2 w))
                  = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (M * p12_l2 w) := by ring
                _ = (n : ℝ) * M * p12_l2 w := by rw [Real.mul_self_sqrt hn0]; ring
      · simp [if_neg hr, p12_l2]
    have hJl : p12_l2 ((((-1 : ℝ) ^ m) • (revMatrix G ^ m)).mulVec w) = p12_l2 w := by
      rw [Matrix.smul_mulVec, p12_l2_smul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hJ1 : ∀ z : DirEdge G → ℝ, p12_l2 ((revMatrix G).mulVec z) = p12_l2 z := by
        intro z
        have hJJ : (revMatrix G).transpose * revMatrix G = (1 : ℝ) • 1 := by
          rw [hJsym, ← sq, hJ2, one_smul]
        simpa using (p12_incidence_l2 1 (by norm_num) (revMatrix G) hJJ).1 z
      induction m with
      | zero => simp
      | succ t iht => rw [pow_succ', ← Matrix.mulVec_mulVec, hJ1, iht]
    rw [h5]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec]
    have htri : p12_l2 ((headMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 1)) *
            (tailMatrix G).transpose).mulVec w -
          (tailMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 2)) *
            (tailMatrix G).transpose).mulVec w -
          (headMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 2)) *
            (headMatrix G).transpose).mulVec w +
          (tailMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 3)) *
            (headMatrix G).transpose).mulVec w +
          (((-1 : ℝ) ^ m) • (revMatrix G ^ m)).mulVec w) ≤
        ((if 0 ≤ (m : ℤ) - 1 then
            (n : ℝ) * (2 * ((((m : ℤ) - 1).toNat : ℝ) + 1) * ρ ^ ((m : ℤ) - 1).toNat) else 0) +
         2 * (if 0 ≤ (m : ℤ) - 2 then
            (n : ℝ) * (2 * ((((m : ℤ) - 2).toNat : ℝ) + 1) * ρ ^ ((m : ℤ) - 2).toNat) else 0) +
         (if 0 ≤ (m : ℤ) - 3 then
            (n : ℝ) * (2 * ((((m : ℤ) - 3).toNat : ℝ) + 1) * ρ ^ ((m : ℤ) - 3).toNat) else 0) +
         1) * p12_l2 w := by
      have b1 := hterm (headMatrix G) (tailMatrix G) ((m : ℤ) - 1) hSl hTtl hTw0 (by omega)
      have b2 := hterm (tailMatrix G) (tailMatrix G) ((m : ℤ) - 2) hTl hTtl hTw0 (by omega)
      have b3 := hterm (headMatrix G) (headMatrix G) ((m : ℤ) - 2) hSl hStl hSw0 (by omega)
      have b4 := hterm (tailMatrix G) (headMatrix G) ((m : ℤ) - 3) hTl hStl hSw0 (by omega)
      have t1 := p12_l2_add
        ((headMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 1)) *
            (tailMatrix G).transpose).mulVec w -
          (tailMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 2)) *
            (tailMatrix G).transpose).mulVec w -
          (headMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 2)) *
            (headMatrix G).transpose).mulVec w +
          (tailMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 3)) *
            (headMatrix G).transpose).mulVec w)
        ((((-1 : ℝ) ^ m) • (revMatrix G ^ m)).mulVec w)
      have t2 := p12_l2_add
        ((headMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 1)) *
            (tailMatrix G).transpose).mulVec w -
          (tailMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 2)) *
            (tailMatrix G).transpose).mulVec w -
          (headMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 2)) *
            (headMatrix G).transpose).mulVec w)
        ((tailMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 3)) *
            (headMatrix G).transpose).mulVec w)
      have t3 := p12_l2_sub
        ((headMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 1)) *
            (tailMatrix G).transpose).mulVec w -
          (tailMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 2)) *
            (tailMatrix G).transpose).mulVec w)
        ((headMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 2)) *
            (headMatrix G).transpose).mulVec w)
      have t4 := p12_l2_sub
        ((headMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 1)) *
            (tailMatrix G).transpose).mulVec w)
        ((tailMatrix G * aeval (graphAdjMatrix G) (p12_vPoly q ((m : ℤ) - 2)) *
            (tailMatrix G).transpose).mulVec w)
      linarith [hJl]
    refine le_trans htri (mul_le_mul_of_nonneg_right ?_ (p12_l2_nonneg w))
    have hn_le : (n : ℝ) ≤ (3 / 2 : ℝ) * ρ ^ 2 := by
      have : (n : ℝ) ≤ (3 / 2 : ℝ) * q := by linarith
      nlinarith
    have hc1 : (if 0 ≤ (m : ℤ) - 1 then
          (n : ℝ) * (2 * ((((m : ℤ) - 1).toNat : ℝ) + 1) * ρ ^ ((m : ℤ) - 1).toNat) else 0) ≤
        3 * (k : ℝ) * ρ ^ k := by
      rw [if_pos (by omega)]
      have ht : ((m : ℤ) - 1).toNat = k - 2 := by omega
      rw [ht]
      have hk2 : ((k - 2 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
        have : ((k - 2 : ℕ) : ℝ) ≤ (k : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        linarith
      have hpk : ρ ^ 2 * ρ ^ (k - 2) = ρ ^ k := by
        rw [← pow_add, show 2 + (k - 2) = k by omega]
      calc (n : ℝ) * (2 * (((k - 2 : ℕ) : ℝ) + 1) * ρ ^ (k - 2))
          ≤ ((3 / 2 : ℝ) * ρ ^ 2) * (2 * (k : ℝ) * ρ ^ (k - 2)) :=
            mul_le_mul hn_le
              (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (le_of_lt hρ_pos) _))
              (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (k - 2)])
                (pow_nonneg (le_of_lt hρ_pos) _))
              (mul_nonneg (by norm_num) (sq_nonneg ρ))
        _ = 3 * (k : ℝ) * (ρ ^ 2 * ρ ^ (k - 2)) := by ring
        _ = 3 * (k : ℝ) * ρ ^ k := by rw [hpk]
    have hc2 : 2 * (if 0 ≤ (m : ℤ) - 2 then
          (n : ℝ) * (2 * ((((m : ℤ) - 2).toNat : ℝ) + 1) * ρ ^ ((m : ℤ) - 2).toNat) else 0) ≤
        5 * (k : ℝ) * ρ ^ k := by
      by_cases h : 0 ≤ (m : ℤ) - 2
      · rw [if_pos h]
        have ht : ((m : ℤ) - 2).toNat = k - 3 := by omega
        rw [ht]
        have hk3 : ((k - 3 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; linarith
        have hpk : ρ ^ 2 * (ρ ^ (k - 3) * ρ) = ρ ^ k := by
          rw [← pow_succ, ← pow_add, show 2 + (k - 3 + 1) = k by omega]
        have h6 : 6 * ρ ^ (k - 3) ≤ 5 * (ρ ^ (k - 3) * ρ) := by
          have h65 : (6 : ℝ) ≤ 5 * ρ := by
            have : (36 : ℝ) ≤ (5 * ρ) ^ 2 := by nlinarith [hρ_sq]
            nlinarith
          nlinarith [pow_nonneg (le_of_lt hρ_pos) (k - 3)]
        calc 2 * ((n : ℝ) * (2 * (((k - 3 : ℕ) : ℝ) + 1) * ρ ^ (k - 3)))
            ≤ 2 * (((3 / 2 : ℝ) * ρ ^ 2) * (2 * (k : ℝ) * ρ ^ (k - 3))) := by
              gcongr
          _ = (k : ℝ) * ρ ^ 2 * (6 * ρ ^ (k - 3)) := by ring
          _ ≤ (k : ℝ) * ρ ^ 2 * (5 * (ρ ^ (k - 3) * ρ)) :=
              mul_le_mul_of_nonneg_left h6
                (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg ρ))
          _ = 5 * (k : ℝ) * (ρ ^ 2 * (ρ ^ (k - 3) * ρ)) := by ring
          _ = 5 * (k : ℝ) * ρ ^ k := by rw [hpk]
      · rw [if_neg h, mul_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k))
          (pow_nonneg (le_of_lt hρ_pos) k)
    have hc3 : (if 0 ≤ (m : ℤ) - 3 then
          (n : ℝ) * (2 * ((((m : ℤ) - 3).toNat : ℝ) + 1) * ρ ^ ((m : ℤ) - 3).toNat) else 0) ≤
        2 * (k : ℝ) * ρ ^ k := by
      by_cases h : 0 ≤ (m : ℤ) - 3
      · rw [if_pos h]
        have ht : ((m : ℤ) - 3).toNat = k - 4 := by omega
        rw [ht]
        have hk4 : ((k - 4 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; linarith
        have hpk : ρ ^ 2 * (ρ ^ 2 * ρ ^ (k - 4)) = ρ ^ k := by
          rw [← pow_add, ← pow_add, show 2 + (2 + (k - 4)) = k by omega]
        have h32 : (3 : ℝ) ≤ 2 * ρ ^ 2 := by linarith
        calc (n : ℝ) * (2 * (((k - 4 : ℕ) : ℝ) + 1) * ρ ^ (k - 4))
            ≤ ((3 / 2 : ℝ) * ρ ^ 2) * (2 * (k : ℝ) * ρ ^ (k - 4)) := by gcongr
          _ = (k : ℝ) * ρ ^ 2 * ρ ^ (k - 4) * 3 := by ring
          _ ≤ (k : ℝ) * ρ ^ 2 * ρ ^ (k - 4) * (2 * ρ ^ 2) :=
              mul_le_mul_of_nonneg_left h32
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg ρ))
                  (pow_nonneg (le_of_lt hρ_pos) _))
          _ = 2 * (k : ℝ) * (ρ ^ 2 * (ρ ^ 2 * ρ ^ (k - 4))) := by ring
          _ = 2 * (k : ℝ) * ρ ^ k := by rw [hpk]
      · rw [if_neg h]
        exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k))
          (pow_nonneg (le_of_lt hρ_pos) k)
    have hc4 : (1 : ℝ) ≤ (k : ℝ) * ρ ^ k := by
      have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hp' : (1 : ℝ) ≤ ρ ^ k := one_le_pow₀ hρ_ge1
      nlinarith
    linarith

open scoped Classical in
private lemma p12_general_mixing {α : Type*} [Fintype α] [Nonempty α]
    (M : Matrix α α ℝ) (c K : ℝ) (hK : 0 ≤ K)
    (hrow : M.mulVec (fun _ => 1) = fun _ => c)
    (hcol : M.transpose.mulVec (fun _ => 1) = fun _ => c)
    (hop : ∀ w : α → ℝ, ∑ x : α, w x = 0 → p12_l2 (M.mulVec w) ≤ K * p12_l2 w)
    (A B : Finset α) :
    |(A.sum (fun x => B.sum (fun y => M x y))) -
        c * (A.card : ℝ) * (B.card : ℝ) / (Fintype.card α : ℝ)| ≤
      K * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
  set N : ℝ := (Fintype.card α : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let fA : α → ℝ := fun x => (if x ∈ A then 1 else 0) - (A.card : ℝ) / N
  let fB : α → ℝ := fun y => (if y ∈ B then 1 else 0) - (B.card : ℝ) / N
  have hfA0 : ∑ x : α, fA x = 0 := by
    simp [fA, Finset.sum_sub_distrib, N, mul_div_cancel₀ _ (ne_of_gt hNpos)]
  have hfB0 : ∑ y : α, fB y = 0 := by
    simp [fB, Finset.sum_sub_distrib, N, mul_div_cancel₀ _ (ne_of_gt hNpos)]
  have hnorm : ∀ S : Finset α,
      p12_l2 (fun x : α => (if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / N) ≤
        Real.sqrt (S.card : ℝ) := by
    intro S
    refine Real.sqrt_le_sqrt ?_
    have hexp : ∑ x : α, ((if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / N) ^ 2 =
        (S.card : ℝ) - (S.card : ℝ) ^ 2 / N := by
      have h1 : ∀ x : α, ((if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / N) ^ 2 =
          (if x ∈ S then (1 : ℝ) else 0) -
            2 * ((S.card : ℝ) / N) * (if x ∈ S then 1 else 0) + ((S.card : ℝ) / N) ^ 2 := by
        intro x; split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [N]
      field_simp
      ring
    rw [hexp]
    have : 0 ≤ (S.card : ℝ) ^ 2 / N := div_nonneg (sq_nonneg _) (le_of_lt hNpos)
    linarith
  have hMperp : ∑ x : α, (M.mulVec fB) x = 0 := by
    calc ∑ x : α, (M.mulVec fB) x
        = dotProduct (fun _ => (1 : ℝ)) (M.mulVec fB) := by simp [dotProduct]
      _ = dotProduct (M.transpose.mulVec (fun _ => 1)) fB := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = c * ∑ y : α, fB y := by simp [hcol, dotProduct, Finset.mul_sum]
      _ = 0 := by rw [hfB0, mul_zero]
  have hdiff : (A.sum (fun x => B.sum (fun y => M x y))) -
      c * (A.card : ℝ) * (B.card : ℝ) / N = ∑ x : α, fA x * (M.mulVec fB x) := by
    have hb : ∀ x : α, M.mulVec fB x = B.sum (fun y => M x y) - c * (B.card : ℝ) / N := by
      intro x
      have h1 : M.mulVec (fun y => if y ∈ B then (1 : ℝ) else 0) x = B.sum (fun y => M x y) := by
        simp [mulVec, dotProduct]
      have h2 : M.mulVec (fun _ => (B.card : ℝ) / N) x = c * (B.card : ℝ) / N := by
        have hsc : (fun _ : α => (B.card : ℝ) / N) =
            ((B.card : ℝ) / N) • (fun _ : α => (1 : ℝ)) := by
          ext; simp
        rw [hsc, Matrix.mulVec_smul, hrow]
        simp [mul_div_assoc, mul_comm]
      change (M.mulVec ((fun y => if y ∈ B then (1 : ℝ) else 0) -
        fun _ => (B.card : ℝ) / N)) x = _
      rw [Matrix.mulVec_sub, Pi.sub_apply, h1, h2]
    have ha : ∑ x : α, fA x * (M.mulVec fB x) =
        A.sum (fun x => M.mulVec fB x) - ((A.card : ℝ) / N) * ∑ x : α, M.mulVec fB x := by
      simp only [fA, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul]
      simp
    rw [ha, hMperp, mul_zero, sub_zero]
    simp_rw [hb]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hdiff]
  calc |∑ x : α, fA x * (M.mulVec fB x)|
      ≤ p12_l2 fA * p12_l2 (M.mulVec fB) := p12_dot_abs_le fA (M.mulVec fB)
    _ ≤ p12_l2 fA * (K * p12_l2 fB) :=
        mul_le_mul_of_nonneg_left (hop fB hfB0) (p12_l2_nonneg fA)
    _ = K * (p12_l2 fA * p12_l2 fB) := by ring
    _ ≤ K * (Real.sqrt (A.card : ℝ) * Real.sqrt (B.card : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hnorm A) (hnorm B) (p12_l2_nonneg fB) (Real.sqrt_nonneg _)) hK
    _ = K * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]

end

open scoped Classical in
/-- Mean-zero `l_2` operator-norm bounds for spherical Chebyshev operators `B_k(A_G)` and non-normal
Hashimoto powers `H ^ (k - 1)`, together with vertex distance-`k` and directed-edge non-backtracking
expander mixing lemmas. -/
theorem hashimoto_spectral_norm_and_mixing
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (n : ℕ) (Λ : ℝ)
    (hn : 3 ≤ n) (hreg : G.IsRegularOfDegree n)
    (hΛ : 2 * Real.sqrt ((n : ℝ) - 1) ≤ Λ) (hspec : HasSpectralBound G Λ) :
    let q : ℝ := (n : ℝ) - 1
    let ρ : ℝ := hashimotoRadius q Λ
    (Real.sqrt q ≤ ρ ∧ ρ ≤ Λ ∧ (Λ = 2 * Real.sqrt q → ρ = Real.sqrt q)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ v : V → ℝ, Finset.univ.sum v = 0 →
      let u := (Polynomial.aeval (graphAdjMatrix G) (sphericalChebB (n : ℝ) k)).mulVec v
      Real.sqrt (Finset.univ.sum (fun x => u x ^ 2)) ≤
        2 * ((k : ℝ) + 1) * ρ ^ k * Real.sqrt (Finset.univ.sum (fun x => v x ^ 2))) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ w : DirEdge G → ℝ, Finset.univ.sum w = 0 →
      let z := (hashimotoMatrix G ^ (k - 1)).mulVec w
      Real.sqrt (Finset.univ.sum (fun e => z e ^ 2)) ≤
        11 * (k : ℝ) * ρ ^ k * Real.sqrt (Finset.univ.sum (fun e => w e ^ 2))) ∧
    (∀ (k : ℕ), 1 ≤ k → (2 * k : ℕ∞) < G.egirth → ∀ A B : Finset V,
      |(distPairsCard G k A B : ℝ) -
          (n : ℝ) * q ^ (k - 1) * (A.card : ℝ) * (B.card : ℝ) / (Fintype.card V : ℝ)| ≤
        2 * ((k : ℝ) + 1) * ρ ^ k * Real.sqrt ((A.card : ℝ) * (B.card : ℝ))) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ S_A S_B : Finset (DirEdge G),
      |(S_A.sum (fun e₁ => S_B.sum (fun e₂ => (hashimotoMatrix G ^ (k - 1)) e₁ e₂))) -
          q ^ (k - 1) * (S_A.card : ℝ) * (S_B.card : ℝ) /
            ((n : ℝ) * (Fintype.card V : ℝ))| ≤
        11 * (k : ℝ) * ρ ^ k * Real.sqrt ((S_A.card : ℝ) * (S_B.card : ℝ))) := by
  intro q ρ
  have hnq : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hq0 : 0 ≤ q := by simp only [q]; linarith
  have hΛ0 : 0 ≤ Λ := le_trans (mul_nonneg (by norm_num) (Real.sqrt_nonneg q)) hΛ
  have hrad := p12_radius_props hq0 hΛ
  have hρ0 : 0 ≤ ρ := le_trans (Real.sqrt_nonneg q) hrad.1
  have hBnorm : ∀ (k : ℕ), 1 ≤ k → ∀ v : V → ℝ, Finset.univ.sum v = 0 →
      p12_l2 ((Polynomial.aeval (graphAdjMatrix G) (sphericalChebB (n : ℝ) k)).mulVec v) ≤
        2 * ((k : ℝ) + 1) * ρ ^ k * p12_l2 v := by
    intro k hk v hv
    refine p12_poly_opnorm_perp G n Λ hreg hΛ0 hspec (sphericalChebB (n : ℝ) k)
      (2 * ((k : ℝ) + 1) * ρ ^ k)
      (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) (pow_nonneg hρ0 k))
      (fun lam hlam => p12_chebB_eval_bound hnq hΛ hlam k hk) v hv
  have hHnorm : ∀ (k : ℕ), 1 ≤ k → ∀ w : DirEdge G → ℝ, Finset.univ.sum w = 0 →
      p12_l2 ((hashimotoMatrix G ^ (k - 1)).mulVec w) ≤
        11 * (k : ℝ) * ρ ^ k * p12_l2 w :=
    fun k hk w hw => p12_hashimoto_opnorm_perp G n Λ hn hreg hΛ hspec k hk w hw
  refine ⟨hrad, hBnorm, hHnorm, ?_, ?_⟩
  · intro k hk hgirth A B
    let M := Polynomial.aeval (graphAdjMatrix G) (sphericalChebB (n : ℝ) k)
    have hrow : M.mulVec (fun _ => 1) = fun _ => (n : ℝ) * q ^ (k - 1) := by
      rw [p12_aeval_mulVec_ones G n hreg, p12_chebB_eval_deg (n : ℝ) k hk]
    have hMsym : M.transpose = M := by
      have hAsym : (graphAdjMatrix G).transpose = graphAdjMatrix G := by
        ext x y; simp [graphAdjMatrix, SimpleGraph.adj_comm]
      have h1 := ((hashimoto_five_term_and_bass_ihara.1 V G n hreg).2.2.2 k hk (by omega) hgirth).1
      ext x y
      simp [Matrix.transpose_apply, M, h1, SimpleGraph.dist_comm]
    have hcol : M.transpose.mulVec (fun _ => 1) = fun _ => (n : ℝ) * q ^ (k - 1) := by
      rw [hMsym]; exact hrow
    have hmix := p12_general_mixing M ((n : ℝ) * q ^ (k - 1)) (2 * ((k : ℝ) + 1) * ρ ^ k)
      (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) (pow_nonneg hρ0 k))
      hrow hcol (hBnorm k hk) A B
    have hind := ((hashimoto_five_term_and_bass_ihara.1 V G n hreg).2.2.2 k hk (by omega) hgirth).1
    have hsum : A.sum (fun x => B.sum (fun y => M x y)) = (distPairsCard G k A B : ℝ) := by
      unfold distPairsCard
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
      exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by
        dsimp only [M]; rw [hind x y]; split_ifs <;> simp))
    rwa [hsum] at hmix
  · intro k hk S_A S_B
    have hEne : Nonempty (DirEdge G) := by
      have hcard := p12_dirEdge_card G n hreg
      have hpos : 0 < Fintype.card (DirEdge G) := by
        rw [hcard]; exact Nat.mul_pos (by omega) Fintype.card_pos
      exact Fintype.card_pos_iff.mp hpos
    rcases p12_simple_relations G n hreg with ⟨hH, hTT, hSS, _, _, hJT, hJS, _, hJsym⟩
    have hH1 : (hashimotoMatrix G).mulVec (fun _ => 1) = fun _ => q := by
      ext e
      have hT1 : (tailMatrix G).transpose.mulVec (fun _ => (1 : ℝ)) = fun _ => (n : ℝ) := by
        have : (fun _ : DirEdge G => (1 : ℝ)) = (tailMatrix G).mulVec (fun _ => 1) := by
          ext e'; simp [Matrix.mulVec, dotProduct, tailMatrix]
        rw [this, Matrix.mulVec_mulVec, hTT, Matrix.smul_mulVec]
        ext; simp
      have hJ1 : (revMatrix G).mulVec (fun _ => (1 : ℝ)) = fun _ => 1 := by
        have ht1 : (fun _ : DirEdge G => (1 : ℝ)) = (tailMatrix G).mulVec (fun _ => 1) := by
          ext e'; simp [Matrix.mulVec, dotProduct, tailMatrix]
        conv_lhs => rw [ht1]
        rw [Matrix.mulVec_mulVec, hJT]
        ext e'; simp [Matrix.mulVec, dotProduct, headMatrix]
      rw [hH, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hT1, hJ1]
      have hS1 : (headMatrix G).mulVec (fun _ => (n : ℝ)) e = (n : ℝ) := by
        simp [Matrix.mulVec, dotProduct, headMatrix]
      simp [hS1, q]
    have hHt1 : (hashimotoMatrix G).transpose.mulVec (fun _ => 1) = fun _ => q := by
      have hHt : (hashimotoMatrix G).transpose =
          tailMatrix G * (headMatrix G).transpose - revMatrix G := by
        rw [hH, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hJsym]
      ext e
      have hS1 : (headMatrix G).transpose.mulVec (fun _ => (1 : ℝ)) = fun _ => (n : ℝ) := by
        have : (fun _ : DirEdge G => (1 : ℝ)) = (headMatrix G).mulVec (fun _ => 1) := by
          ext e'; simp [Matrix.mulVec, dotProduct, headMatrix]
        rw [this, Matrix.mulVec_mulVec, hSS, Matrix.smul_mulVec]
        ext; simp
      have hJ1 : (revMatrix G).mulVec (fun _ => (1 : ℝ)) = fun _ => 1 := by
        have hs1 : (fun _ : DirEdge G => (1 : ℝ)) = (headMatrix G).mulVec (fun _ => 1) := by
          ext e'; simp [Matrix.mulVec, dotProduct, headMatrix]
        conv_lhs => rw [hs1]
        rw [Matrix.mulVec_mulVec, hJS]
        ext e'; simp [Matrix.mulVec, dotProduct, tailMatrix]
      rw [hHt, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hS1, hJ1]
      have hT1 : (tailMatrix G).mulVec (fun _ => (n : ℝ)) e = (n : ℝ) := by
        simp [Matrix.mulVec, dotProduct, tailMatrix]
      simp [hT1, q]
    have hpow1 : ∀ (B : Matrix (DirEdge G) (DirEdge G) ℝ),
        B.mulVec (fun _ => 1) = (fun _ => q) →
        ∀ r : ℕ, (B ^ r).mulVec (fun _ => 1) = fun _ => q ^ r := by
      intro B hB r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihr]
        have : (fun _ : DirEdge G => q ^ r) = (q ^ r) • (fun _ : DirEdge G => (1 : ℝ)) := by
          ext; simp
        rw [this, Matrix.mulVec_smul, hB]
        ext; simp [pow_succ]
    have hmix := p12_general_mixing (hashimotoMatrix G ^ (k - 1)) (q ^ (k - 1))
      (11 * (k : ℝ) * ρ ^ k)
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) (pow_nonneg hρ0 k))
      (hpow1 _ hH1 (k - 1))
      (by rw [Matrix.transpose_pow]; exact hpow1 _ hHt1 (k - 1))
      (hHnorm k hk) S_A S_B
    have hcard : (Fintype.card (DirEdge G) : ℝ) = (n : ℝ) * (Fintype.card V : ℝ) := by
      exact_mod_cast p12_dirEdge_card G n hreg
    rwa [hcard] at hmix

section

open Finset Matrix Polynomial

open scoped Classical in
private lemma p12_hashimoto_pow_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∀ (m : ℕ) (e₁ e₂ : DirEdge G), 0 ≤ (hashimotoMatrix G ^ m) e₁ e₂
  | 0, e₁, e₂ => by simp [one_apply]; split_ifs <;> norm_num
  | m + 1, e₁, e₂ => by
    rw [pow_succ', mul_apply]
    refine Finset.sum_nonneg (fun e _ => mul_nonneg ?_ (p12_hashimoto_pow_nonneg G m e e₂))
    simp only [hashimotoMatrix]; split_ifs <;> norm_num

open scoped Classical in
private lemma p12_hashimoto_pow_ge_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∀ (m : ℕ) (e₁ e₂ : DirEdge G) (f : Fin (m + 2) → V),
      p12_isNBWalk G (m + 1) e₁.1.1 e₂.1.2 f →
      f 1 = e₁.1.2 → f ⟨m, by omega⟩ = e₂.1.1 →
      1 ≤ (hashimotoMatrix G ^ m) e₁ e₂
  | 0, e₁, e₂, f, hf, hf1, hfm => by
    have he : e₁ = e₂ := Subtype.ext (Prod.ext (hf.1.symm.trans hfm) (hf1.symm.trans hf.2.1))
    subst he; simp
  | m + 1, e₁, e₂, f, hf, hf1, hfm => by
    have hadj : G.Adj (f 1) (f ⟨2, by omega⟩) := hf.2.2.1 1 (by omega)
    let em : DirEdge G := ⟨(f 1, f ⟨2, by omega⟩), hadj⟩
    have hH1 : hashimotoMatrix G e₁ em = 1 := by
      simp only [hashimotoMatrix, em, ite_eq_left_iff, not_and]
      intro h
      exfalso
      have hnb : f ⟨2, by omega⟩ ≠ e₁.1.1 := by
        have := hf.2.2.2 0 (by omega); rwa [← hf.1]
      exact (h hf1.symm) hnb
    let g : Fin (m + 2) → V := fun t => f t.succ
    have hg : p12_isNBWalk G (m + 1) em.1.1 e₂.1.2 g :=
      ⟨rfl, hf.2.1, fun i hi => hf.2.2.1 (i + 1) (by omega),
        fun i hi => hf.2.2.2 (i + 1) (by omega)⟩
    have hge := p12_hashimoto_pow_ge_one G m em e₂ g hg rfl hfm
    rw [pow_succ', mul_apply]
    calc (1 : ℝ) ≤ hashimotoMatrix G e₁ em * (hashimotoMatrix G ^ m) em e₂ := by
          rw [hH1, one_mul]; exact hge
      _ ≤ ∑ x : DirEdge G, hashimotoMatrix G e₁ x * (hashimotoMatrix G ^ m) x e₂ :=
          Finset.single_le_sum
            (fun x _ => mul_nonneg (by simp only [hashimotoMatrix]; split_ifs <;> norm_num)
              (p12_hashimoto_pow_nonneg G m x e₂))
            (mem_univ em)

private lemma p12_nbWalk_rev {V : Type*} (G : SimpleGraph V) {k : ℕ} {x y : V}
    {f : Fin (k + 1) → V} (hf : p12_isNBWalk G k x y f) :
    p12_isNBWalk G k y x (fun t => f ⟨k - t.1, by omega⟩) := by
  refine ⟨by simpa using hf.2.1, by simpa using hf.1, ?_, ?_⟩
  · intro i hi
    have ha := (hf.2.2.1 (k - 1 - i) (by omega)).symm
    have e1 : (⟨k - 1 - i + 1, by omega⟩ : Fin (k + 1)) = ⟨k - i, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have e2 : (⟨k - 1 - i, by omega⟩ : Fin (k + 1)) = ⟨k - (i + 1), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rwa [e1, e2] at ha
  · intro i hi heq
    apply hf.2.2.2 (k - (i + 2)) (by omega)
    have e1 : (⟨k - (i + 2) + 2, by omega⟩ : Fin (k + 1)) = ⟨k - i, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [e1]; exact heq.symm

open scoped Classical in
private lemma p12_solved_le_hashimoto_sum {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hreg : G.IsRegularOfDegree n) (hgirth : (2 * k : ℕ∞) < G.egirth)
    (A B : Finset V) (fA fB : V → V)
    (hfA : ∀ x ∈ A, G.Adj x (fA x)) (hfB : ∀ y ∈ B, G.Adj y (fB y)) :
    ∃ S_A S_B : Finset (DirEdge G),
      S_A.card = A.card ∧ S_B.card = B.card ∧
      (((A ×ˢ B).filter (fun p : V × V =>
          G.dist p.1 p.2 = k ∧ G.dist (fA p.1) p.2 = k - 1 ∧
            G.dist (fB p.2) p.1 = k - 1)).card : ℝ) ≤
        S_A.sum (fun e₁ => S_B.sum (fun e₂ => (hashimotoMatrix G ^ (k - 1)) e₁ e₂)) := by
  have huniq := ((hashimoto_five_term_and_bass_ihara.1 V G n hreg).2.2.2 k hk (by omega) hgirth).2.1
  let eA : { x // x ∈ A } → DirEdge G := fun x => ⟨(x.1, fA x.1), hfA x.1 x.2⟩
  let eB : { y // y ∈ B } → DirEdge G := fun y => ⟨(fB y.1, y.1), (hfB y.1 y.2).symm⟩
  have heA_inj : Function.Injective eA := fun x₁ x₂ h =>
    Subtype.ext (congrArg (fun e : DirEdge G => e.1.1) h)
  have heB_inj : Function.Injective eB := fun y₁ y₂ h =>
    Subtype.ext (congrArg (fun e : DirEdge G => e.1.2) h)
  let S_A : Finset (DirEdge G) := A.attach.image eA
  let S_B : Finset (DirEdge G) := B.attach.image eB
  have hcA : S_A.card = A.card := by
    rw [Finset.card_image_of_injective _ heA_inj, Finset.card_attach]
  have hcB : S_B.card = B.card := by
    rw [Finset.card_image_of_injective _ heB_inj, Finset.card_attach]
  refine ⟨S_A, S_B, hcA, hcB, ?_⟩
  let F := (A ×ˢ B).filter (fun p : V × V =>
    G.dist p.1 p.2 = k ∧ G.dist (fA p.1) p.2 = k - 1 ∧ G.dist (fB p.2) p.1 = k - 1)
  have hsum_eq : S_A.sum (fun e₁ => S_B.sum (fun e₂ => (hashimotoMatrix G ^ (k - 1)) e₁ e₂)) =
      (S_A ×ˢ S_B).sum (fun p => (hashimotoMatrix G ^ (k - 1)) p.1 p.2) :=
    (Finset.sum_product S_A S_B (fun p => (hashimotoMatrix G ^ (k - 1)) p.1 p.2)).symm
  rw [hsum_eq]
  let φ : V × V → DirEdge G × DirEdge G := fun p =>
    if h : p.1 ∈ A ∧ p.2 ∈ B then (eA ⟨p.1, h.1⟩, eB ⟨p.2, h.2⟩)
    else
      have hne : Nonempty (DirEdge G) := by
        obtain ⟨x₀⟩ := ‹Nonempty V›
        have hpos : 0 < (G.neighborFinset x₀).card := by
          rw [← SimpleGraph.degree, hreg x₀]; omega
        obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hpos
        exact ⟨⟨(x₀, y₀), (SimpleGraph.mem_neighborFinset _ _ _).mp hy₀⟩⟩
      (Classical.arbitrary _, Classical.arbitrary _)
  have hφ_mem : ∀ p ∈ F, φ p ∈ S_A ×ˢ S_B := by
    intro p hp
    have hAB : p.1 ∈ A ∧ p.2 ∈ B := Finset.mem_product.mp (Finset.mem_of_mem_filter p hp)
    simp only [φ, dif_pos hAB, mem_product]
    exact ⟨mem_image_of_mem eA (mem_attach A ⟨p.1, hAB.1⟩),
      mem_image_of_mem eB (mem_attach B ⟨p.2, hAB.2⟩)⟩
  have hφ_inj : Set.InjOn φ (↑F : Set (V × V)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1 ∈ A ∧ p₁.2 ∈ B := Finset.mem_product.mp (Finset.mem_of_mem_filter p₁ hp₁)
    have h2 : p₂.1 ∈ A ∧ p₂.2 ∈ B := Finset.mem_product.mp (Finset.mem_of_mem_filter p₂ hp₂)
    simp only [φ, dif_pos h1, dif_pos h2, Prod.mk.injEq] at heq
    exact Prod.ext (congrArg Subtype.val (heA_inj heq.1)) (congrArg Subtype.val (heB_inj heq.2))
  calc (F.card : ℝ) = ∑ _p ∈ F, (1 : ℝ) := by simp
    _ ≤ ∑ p ∈ F, (hashimotoMatrix G ^ (k - 1)) (φ p).1 (φ p).2 := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hmem := Finset.mem_filter.mp hp
        have hAB := Finset.mem_product.mp hmem.1
        rcases hmem.2 with ⟨hd, hdA, hdB⟩
        simp only [φ, dif_pos hAB]
        obtain ⟨f, hf⟩ := p12_nbWalk_of_dist G hd hk
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        have hf1 : f 1 = fA p.1 := by
          obtain ⟨u, _, hu⟩ := huniq p.1 p.2 hd
          have h1 : f 1 = u := hu (f 1) ⟨by rw [← hf.1]; exact hf.2.2.1 0 (by omega), by
            let g : Fin (m + 1) → V := fun t => f t.succ
            have hg : p12_isNBWalk G m (f 1) p.2 g :=
              ⟨rfl, hf.2.1, fun i hi => hf.2.2.1 (i + 1) (by omega),
                fun i hi => hf.2.2.2 (i + 1) (by omega)⟩
            simpa using p12_dist_eq_of_nbWalk G hgirth (by omega) hg⟩
          have h2 : fA p.1 = u := hu (fA p.1) ⟨hfA p.1 hAB.1, hdA⟩
          exact h1.trans h2.symm
        have hfm : f ⟨m, by omega⟩ = fB p.2 := by
          have hdyx : G.dist p.2 p.1 = m + 1 := by rwa [SimpleGraph.dist_comm]
          obtain ⟨u, _, hu⟩ := huniq p.2 p.1 hdyx
          have hrev := p12_nbWalk_rev G hf
          have h1 : f ⟨m, by omega⟩ = u := hu (f ⟨m, by omega⟩)
            ⟨by
              exact (hf.2.1 ▸ hf.2.2.1 m (Nat.lt_succ_self m)).symm,
             by
              let g : Fin (m + 1) → V := fun t => f ⟨m - t.1, by omega⟩
              have hg : p12_isNBWalk G m (f ⟨m, by omega⟩) p.1 g :=
                ⟨rfl, by simpa [g] using hf.1,
                  fun i hi => by
                    have ha := (hf.2.2.1 (m - 1 - i) (by omega)).symm
                    have e1 : f ⟨m - 1 - i + 1, by omega⟩ = g ⟨i, by omega⟩ :=
                      congrArg f (Fin.ext (by dsimp only; omega))
                    have e2 : f ⟨m - 1 - i, by omega⟩ = g ⟨i + 1, by omega⟩ :=
                      congrArg f (Fin.ext (by dsimp only; omega))
                    rwa [e1, e2] at ha,
                  fun i hi heq => hf.2.2.2 (m - (i + 2)) (by omega)
                    ((congrArg f (Fin.ext (by dsimp only; omega))).trans heq.symm)⟩
              simpa using p12_dist_eq_of_nbWalk G hgirth (by omega) hg⟩
          have h2 : fB p.2 = u := hu (fB p.2) ⟨hfB p.2 hAB.2, hdB⟩
          exact h1.trans h2.symm
        exact p12_hashimoto_pow_ge_one G m (eA ⟨p.1, hAB.1⟩) (eB ⟨p.2, hAB.2⟩) f hf hf1 hfm
    _ = ∑ q ∈ F.image φ, (hashimotoMatrix G ^ (k - 1)) q.1 q.2 :=
        (Finset.sum_image (f := fun q : DirEdge G × DirEdge G =>
          (hashimotoMatrix G ^ (k - 1)) q.1 q.2) hφ_inj).symm
    _ ≤ ∑ q ∈ S_A ×ˢ S_B, (hashimotoMatrix G ^ (k - 1)) q.1 q.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hφ_mem)
          (fun q _ _ => p12_hashimoto_pow_nonneg G (k - 1) q.1 q.2)

open scoped Classical in
private lemma p12_terminal_dist_le_hashimoto {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (n k : ℕ) (Λ : ℝ)
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hreg : G.IsRegularOfDegree n) (hgirth : (2 * k : ℕ∞) < G.egirth)
    (hΛ : 2 * Real.sqrt ((n : ℝ) - 1) ≤ Λ) (hspec : HasSpectralBound G Λ)
    (A B : Finset V) (hterm : IsTerminalRect G k A B) :
    (distPairsCard G k A B : ℝ) ≤
      ((n : ℝ) - 1) ^ (k - 1) * (A.card : ℝ) * (B.card : ℝ) /
        ((n : ℝ) * (Fintype.card V : ℝ)) +
      11 * (k : ℝ) * hashimotoRadius ((n : ℝ) - 1) Λ ^ k *
        Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
  let fA : V → V := fun x =>
    if hx : x ∈ A then Classical.choose (hterm.1 x hx) else x
  let fB : V → V := fun y =>
    if hy : y ∈ B then Classical.choose (hterm.2 y hy) else y
  have hfA : ∀ x ∈ A, G.Adj x (fA x) := fun x hx => by
    simp only [fA, dif_pos hx]; exact (Classical.choose_spec (hterm.1 x hx)).1
  have hfB : ∀ y ∈ B, G.Adj y (fB y) := fun y hy => by
    simp only [fB, dif_pos hy]; exact (Classical.choose_spec (hterm.2 y hy)).1
  obtain ⟨S_A, S_B, hcA, hcB, hle⟩ :=
    p12_solved_le_hashimoto_sum G n k hn hk hreg hgirth A B fA fB hfA hfB
  have heq : ((A ×ˢ B).filter (fun p : V × V =>
      G.dist p.1 p.2 = k ∧ G.dist (fA p.1) p.2 = k - 1 ∧
        G.dist (fB p.2) p.1 = k - 1)) =
      (A ×ˢ B).filter (fun p : V × V => G.dist p.1 p.2 = k) := by
    ext p
    simp only [mem_filter, mem_product]
    refine ⟨fun ⟨h1, h2, _, _⟩ => ⟨h1, h2⟩, fun ⟨⟨hA, hB⟩, hd⟩ => ⟨⟨hA, hB⟩, hd, ?_, ?_⟩⟩
    · simp only [fA, dif_pos hA]
      exact (Classical.choose_spec (hterm.1 p.1 hA)).2 p.2 hB hd
    · simp only [fB, dif_pos hB]
      exact (Classical.choose_spec (hterm.2 p.2 hB)).2 p.1 hA hd
  rw [heq] at hle
  have hmix := (hashimoto_spectral_norm_and_mixing G n Λ hn hreg hΛ hspec).2.2.2.2 k hk S_A S_B
  rw [hcA, hcB] at hmix
  have hup := (abs_le.mp hmix).2
  change (distPairsCard G k A B : ℝ) ≤ _ at hle
  linarith

end

open scoped Classical in
/-- Spectral upper bounds on the area `|A| * |B|` of two-sided, Ramanujan, one-sided, and
distance-`k`-avoiding combinatorial rectangles in any finite `n`-regular graph with girth strictly
greater than `2 * k`. -/
theorem terminal_rectangle_area_bounds
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (n k : ℕ) (Λ : ℝ)
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hreg : G.IsRegularOfDegree n) (hgirth : (2 * k : ℕ∞) < G.egirth)
    (hΛ : 2 * Real.sqrt ((n : ℝ) - 1) ≤ Λ) (hspec : HasSpectralBound G Λ) :
    let q : ℝ := (n : ℝ) - 1
    let ρ : ℝ := hashimotoRadius q Λ
    (∀ A B : Finset V, A.Nonempty → B.Nonempty → IsTerminalRect G k A B →
      (A.card : ℝ) * (B.card : ℝ) <
        225 * (k : ℝ) ^ 2 * (ρ / q) ^ (2 * k) * (Fintype.card V : ℝ) ^ 2) ∧
    (Λ = 2 * Real.sqrt q →
      ∀ A B : Finset V, A.Nonempty → B.Nonempty → IsTerminalRect G k A B →
        (A.card : ℝ) * (B.card : ℝ) <
          225 * (k : ℝ) ^ 2 / q ^ k * (Fintype.card V : ℝ) ^ 2) ∧
    (∀ A B : Finset V, IsOneSidedTerminalRect G k A B →
      (A.card : ℝ) * (B.card : ℝ) ≤
        225 * (k : ℝ) ^ 2 * (n : ℝ) * (ρ / q) ^ (2 * k) * (Fintype.card V : ℝ) ^ 2) ∧
    (∀ A B : Finset V, distPairsCard G k A B = 0 →
      (A.card : ℝ) * (B.card : ℝ) ≤
        4 * ((k : ℝ) + 1) ^ 2 * (ρ / q) ^ (2 * k) * (Fintype.card V : ℝ) ^ 2) := by
  intro q ρ
  have hmixAll := hashimoto_spectral_norm_and_mixing G n Λ hn hreg hΛ hspec
  have hnq : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hkq : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hq : 2 ≤ q := by simp only [q]; linarith
  have hqpos : 0 < q := by linarith
  have hnpos : 0 < (n : ℝ) := by linarith
  have hNpos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hρpos : 0 < ρ := lt_of_lt_of_le (Real.sqrt_pos.mpr hqpos) hmixAll.1.1
  have hqk_eq : q * q ^ (k - 1) = q ^ k := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have htwo : ∀ A B : Finset V, A.Nonempty → B.Nonempty → IsTerminalRect G k A B →
      (A.card : ℝ) * (B.card : ℝ) <
        225 * (k : ℝ) ^ 2 * (ρ / q) ^ (2 * k) * (Fintype.card V : ℝ) ^ 2 := by
    intro A B hA hB hterm
    set P : ℝ := (A.card : ℝ) * (B.card : ℝ)
    set N : ℝ := (Fintype.card V : ℝ)
    have hPpos : 0 < P := mul_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr hB.card_pos)
    have hsPpos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hPpos
    have hlow := (abs_le.mp (hmixAll.2.2.2.1 k hk hgirth A B)).1
    have hup := p12_terminal_dist_le_hashimoto G n k Λ hn hk hreg hgirth hΛ hspec A B hterm
    have hgap : ((n : ℝ) - 1 / (n : ℝ)) * q ^ (k - 1) * P / N ≤
        (2 * ((k : ℝ) + 1) + 11 * (k : ℝ)) * ρ ^ k * Real.sqrt P := by
      have hrew : (n : ℝ) * q ^ (k - 1) * (A.card : ℝ) * (B.card : ℝ) / N -
          q ^ (k - 1) * (A.card : ℝ) * (B.card : ℝ) / ((n : ℝ) * N) =
          ((n : ℝ) - 1 / (n : ℝ)) * q ^ (k - 1) * P / N := by
        simp only [P]; field_simp
      linarith
    have hstrict : q < (n : ℝ) - 1 / (n : ℝ) := by
      have : 1 / (n : ℝ) < 1 := by rw [div_lt_one hnpos]; linarith
      simp only [q]; linarith
    have h15 : 2 * ((k : ℝ) + 1) + 11 * (k : ℝ) ≤ 15 * (k : ℝ) := by linarith
    have hlt : q ^ k * P / N < 15 * (k : ℝ) * ρ ^ k * Real.sqrt P := by
      calc q ^ k * P / N = q * q ^ (k - 1) * P / N := by rw [hqk_eq]
        _ < ((n : ℝ) - 1 / (n : ℝ)) * q ^ (k - 1) * P / N := by
            refine div_lt_div_of_pos_right ?_ hNpos
            exact mul_lt_mul_of_pos_right
              (mul_lt_mul_of_pos_right hstrict (pow_pos hqpos _)) hPpos
        _ ≤ (2 * ((k : ℝ) + 1) + 11 * (k : ℝ)) * ρ ^ k * Real.sqrt P := hgap
        _ ≤ 15 * (k : ℝ) * ρ ^ k * Real.sqrt P :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h15 (pow_nonneg (le_of_lt hρpos) k))
              (le_of_lt hsPpos)
    have hsqrt_lt : Real.sqrt P < 15 * (k : ℝ) * (ρ / q) ^ k * N := by
      have hqkp : 0 < q ^ k := pow_pos hqpos k
      rw [div_lt_iff₀ hNpos] at hlt
      have hPs : P = Real.sqrt P * Real.sqrt P := (Real.mul_self_sqrt (le_of_lt hPpos)).symm
      have h1 : q ^ k * Real.sqrt P < 15 * (k : ℝ) * ρ ^ k * N :=
        lt_of_mul_lt_mul_right (show (q ^ k * Real.sqrt P) * Real.sqrt P <
          (15 * (k : ℝ) * ρ ^ k * N) * Real.sqrt P by
            calc (q ^ k * Real.sqrt P) * Real.sqrt P = q ^ k * P := by rw [mul_assoc, ← hPs]
              _ < 15 * (k : ℝ) * ρ ^ k * Real.sqrt P * N := hlt
              _ = (15 * (k : ℝ) * ρ ^ k * N) * Real.sqrt P := by ring) (le_of_lt hsPpos)
      rw [div_pow, show 15 * (k : ℝ) * (ρ ^ k / q ^ k) * N =
        (15 * (k : ℝ) * ρ ^ k * N) / q ^ k by ring, lt_div_iff₀ hqkp]
      linarith
    have hsq := pow_lt_pow_left₀ hsqrt_lt (le_of_lt hsPpos) (show 2 ≠ 0 by omega)
    rw [Real.sq_sqrt (le_of_lt hPpos)] at hsq
    calc P < (15 * (k : ℝ) * (ρ / q) ^ k * N) ^ 2 := hsq
      _ = 225 * (k : ℝ) ^ 2 * (ρ / q) ^ (2 * k) * N ^ 2 := by
          rw [mul_comm 2 k, pow_mul]; ring
  refine ⟨htwo, ?_, ?_, ?_⟩
  · intro hram A B hA hB hterm
    have hρeq : ρ = Real.sqrt q := hmixAll.1.2.2 hram
    have hpow : (ρ / q) ^ (2 * k) = 1 / q ^ k := by
      rw [pow_mul, div_pow, hρeq, Real.sq_sqrt (le_of_lt hqpos)]
      have : q / q ^ 2 = 1 / q := by field_simp
      rw [this, one_div, inv_pow, one_div]
    have ht := htwo A B hA hB hterm; rw [hpow] at ht; convert ht using 1; ring
  · intro A B hone
    by_cases hAB : A.card = 0 ∨ B.card = 0
    · rcases hAB with h0 | h0 <;> simp only [h0, Nat.cast_zero, zero_mul, mul_zero]
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (le_of_lt hnpos)) (pow_nonneg (div_nonneg (le_of_lt hρpos) (le_of_lt hqpos)) _))
          (sq_nonneg _)
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (le_of_lt hnpos)) (pow_nonneg (div_nonneg (le_of_lt hρpos) (le_of_lt hqpos)) _))
          (sq_nonneg _)
    · push Not at hAB
      set P : ℝ := (A.card : ℝ) * (B.card : ℝ)
      set N : ℝ := (Fintype.card V : ℝ)
      have hPpos : 0 < P := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAB.1))
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAB.2))
      have hsPpos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hPpos
      let fA : V → V := fun x => if hx : x ∈ A then Classical.choose (hone x hx) else x
      have hfA : ∀ x ∈ A, G.Adj x (fA x) := fun x hx => by
        simp only [fA, dif_pos hx]; exact (Classical.choose_spec (hone x hx)).1
      have hfAd : ∀ x ∈ A, ∀ y ∈ B, G.dist x y = k → G.dist (fA x) y = k - 1 :=
        fun x hx y hy hd => by
          simp only [fA, dif_pos hx]; exact (Classical.choose_spec (hone x hx)).2 y hy hd
      let eA : { x // x ∈ A } → DirEdge G := fun x => ⟨(x.1, fA x.1), hfA x.1 x.2⟩
      have heA_inj : Function.Injective eA := fun x₁ x₂ h =>
        Subtype.ext (congrArg (fun e : DirEdge G => e.1.1) h)
      let S_A : Finset (DirEdge G) := A.attach.image eA
      let S_B : Finset (DirEdge G) := Finset.univ.filter (fun e : DirEdge G => e.1.2 ∈ B)
      have hcA : S_A.card = A.card := by
        rw [Finset.card_image_of_injective _ heA_inj, Finset.card_attach]
      have hcB : S_B.card = n * B.card := by
        have hpart : S_B = B.biUnion (fun y =>
            Finset.univ.filter (fun e : DirEdge G => e.1.2 = y)) := by
          ext e; simp [S_B]
        rw [hpart, Finset.card_biUnion (fun y₁ _ y₂ _ hne =>
          Finset.disjoint_left.mpr (fun e h1 h2 => by
            simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)))]
        have hdeg : ∀ y : V, (Finset.univ.filter (fun e : DirEdge G => e.1.2 = y)).card = n := by
          intro y
          rw [← hreg y, SimpleGraph.degree]
          exact Finset.card_bij (fun e _ => e.1.1)
            (fun e he => (SimpleGraph.mem_neighborFinset G y e.1.1).mpr
              ((Finset.mem_filter.mp he).2 ▸ e.2.symm))
            (fun e₁ h₁ e₂ h₂ h => Subtype.ext (Prod.ext h
              ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)))
            (fun u hu => ⟨⟨(u, y), ((SimpleGraph.mem_neighborFinset G y u).mp hu).symm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        simp [hdeg, mul_comm]
      have huniq :=
        ((hashimoto_five_term_and_bass_ihara.1 V G n hreg).2.2.2 k hk (by omega) hgirth).2.1
      have hdist_le : (distPairsCard G k A B : ℝ) ≤
          S_A.sum (fun e₁ => S_B.sum (fun e₂ => (hashimotoMatrix G ^ (k - 1)) e₁ e₂)) := by
        rw [← Finset.sum_product S_A S_B (fun p => (hashimotoMatrix G ^ (k - 1)) p.1 p.2)]
        let F := (A ×ˢ B).filter (fun p : V × V => G.dist p.1 p.2 = k)
        have hch : ∀ p : V × V, p ∈ F →
            ∃ q : DirEdge G × DirEdge G, q ∈ S_A ×ˢ S_B ∧
              q.1.1.1 = p.1 ∧ q.2.1.2 = p.2 ∧
              1 ≤ (hashimotoMatrix G ^ (k - 1)) q.1 q.2 := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hABp, hd⟩
          rcases Finset.mem_product.mp hABp with ⟨hAp, hBp⟩
          obtain ⟨f, hf⟩ := p12_nbWalk_of_dist G hd hk
          obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
          have hf1 : f 1 = fA p.1 := by
            obtain ⟨u, _, hu⟩ := huniq p.1 p.2 hd
            have h1 : f 1 = u := hu (f 1) ⟨by rw [← hf.1]; exact hf.2.2.1 0 (by omega), by
              let g : Fin (m + 1) → V := fun t => f t.succ
              have hg : p12_isNBWalk G m (f 1) p.2 g :=
                ⟨rfl, hf.2.1, fun i hi => hf.2.2.1 (i + 1) (by omega),
                  fun i hi => hf.2.2.2 (i + 1) (by omega)⟩
              simpa using p12_dist_eq_of_nbWalk G hgirth (by omega) hg⟩
            exact h1.trans (hu (fA p.1) ⟨hfA p.1 hAp, hfAd p.1 hAp p.2 hBp hd⟩).symm
          have hadjm : G.Adj (f ⟨m, by omega⟩) p.2 := by
            simpa [hf.2.1] using hf.2.2.1 m (by omega)
          let e₂ : DirEdge G := ⟨(f ⟨m, by omega⟩, p.2), hadjm⟩
          refine ⟨(eA ⟨p.1, hAp⟩, e₂), Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem eA (Finset.mem_attach A ⟨p.1, hAp⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBp⟩⟩, rfl, rfl, ?_⟩
          simpa using p12_hashimoto_pow_ge_one G m (eA ⟨p.1, hAp⟩) e₂ f hf hf1 rfl
        let ψ : { p // p ∈ F } → DirEdge G × DirEdge G := fun p => Classical.choose (hch p.1 p.2)
        have hψ_inj : Function.Injective ψ := fun p₁ p₂ h => by
          have s1 := Classical.choose_spec (hch p₁.1 p₁.2)
          have s2 := Classical.choose_spec (hch p₂.1 p₂.2)
          apply Subtype.ext; apply Prod.ext
          · exact s1.2.1.symm.trans ((congrArg (fun q => q.1.1.1) h).trans s2.2.1)
          · exact s1.2.2.1.symm.trans ((congrArg (fun q => q.2.1.2) h).trans s2.2.2.1)
        calc (F.card : ℝ) = (F.attach.card : ℝ) := by rw [Finset.card_attach]
          _ = ∑ _p ∈ F.attach, (1 : ℝ) := by simp
          _ ≤ ∑ p ∈ F.attach, (hashimotoMatrix G ^ (k - 1)) (ψ p).1 (ψ p).2 :=
              Finset.sum_le_sum (fun p _ => (Classical.choose_spec (hch p.1 p.2)).2.2.2)
          _ = ∑ q ∈ F.attach.image ψ, (hashimotoMatrix G ^ (k - 1)) q.1 q.2 :=
              (Finset.sum_image (f := fun q : DirEdge G × DirEdge G =>
                (hashimotoMatrix G ^ (k - 1)) q.1 q.2) (fun _ _ _ _ h => hψ_inj h)).symm
          _ ≤ ∑ q ∈ S_A ×ˢ S_B, (hashimotoMatrix G ^ (k - 1)) q.1 q.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.image_subset_iff.mpr (fun p _ =>
                  (Classical.choose_spec (hch p.1 p.2)).1))
                (fun q _ _ => p12_hashimoto_pow_nonneg G (k - 1) q.1 q.2)
      have hlow := (abs_le.mp (hmixAll.2.2.2.1 k hk hgirth A B)).1
      have hup := (abs_le.mp (hmixAll.2.2.2.2 k hk S_A S_B)).2
      rw [hcA, hcB, Nat.cast_mul] at hup
      have hsr : Real.sqrt ((A.card : ℝ) * ((n : ℝ) * (B.card : ℝ))) =
          Real.sqrt (n : ℝ) * Real.sqrt P := by
        rw [show (A.card : ℝ) * ((n : ℝ) * (B.card : ℝ)) = (n : ℝ) * P by simp [P]; ring,
          Real.sqrt_mul (le_of_lt hnpos)]
      have hmain : q ^ (k - 1) * (A.card : ℝ) * ((n : ℝ) * (B.card : ℝ)) / ((n : ℝ) * N) =
          q ^ (k - 1) * P / N := by simp only [P]; field_simp
      rw [hsr, hmain] at hup
      have hgap : q ^ k * P / N ≤
          (2 * ((k : ℝ) + 1) + 11 * (k : ℝ) * Real.sqrt (n : ℝ)) * ρ ^ k * Real.sqrt P := by
        have hsub : (n : ℝ) * q ^ (k - 1) * (A.card : ℝ) * (B.card : ℝ) / N -
            q ^ (k - 1) * P / N = q ^ k * P / N := by
          rw [← hqk_eq]; simp only [q, P]; field_simp
        linarith
      have hsn1 : 1 ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have h15 : 2 * ((k : ℝ) + 1) + 11 * (k : ℝ) * Real.sqrt (n : ℝ) ≤
          15 * (k : ℝ) * Real.sqrt (n : ℝ) := by nlinarith
      have hle' : q ^ k * P / N ≤
          15 * (k : ℝ) * Real.sqrt (n : ℝ) * ρ ^ k * Real.sqrt P :=
        le_trans hgap (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h15 (pow_nonneg (le_of_lt hρpos) k)) (le_of_lt hsPpos))
      have hsqrt_le : Real.sqrt P ≤
          15 * (k : ℝ) * Real.sqrt (n : ℝ) * (ρ / q) ^ k * N := by
        have hqkp : 0 < q ^ k := pow_pos hqpos k
        rw [div_le_iff₀ hNpos] at hle'
        have h1 : q ^ k * Real.sqrt P ≤ 15 * (k : ℝ) * Real.sqrt (n : ℝ) * ρ ^ k * N :=
          le_of_mul_le_mul_right (show (q ^ k * Real.sqrt P) * Real.sqrt P ≤
            (15 * (k : ℝ) * Real.sqrt (n : ℝ) * ρ ^ k * N) * Real.sqrt P by
              calc (q ^ k * Real.sqrt P) * Real.sqrt P = q ^ k * P := by
                    rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hPpos)]
                _ ≤ 15 * (k : ℝ) * Real.sqrt (n : ℝ) * ρ ^ k * Real.sqrt P * N := hle'
                _ = (15 * (k : ℝ) * Real.sqrt (n : ℝ) * ρ ^ k * N) * Real.sqrt P := by ring)
            hsPpos
        rw [div_pow, show 15 * (k : ℝ) * Real.sqrt (n : ℝ) * (ρ ^ k / q ^ k) * N =
          (15 * (k : ℝ) * Real.sqrt (n : ℝ) * ρ ^ k * N) / q ^ k by ring, le_div_iff₀ hqkp]
        linarith
      have hsq := pow_le_pow_left₀ (le_of_lt hsPpos) hsqrt_le 2
      rw [Real.sq_sqrt (le_of_lt hPpos)] at hsq
      calc P ≤ (15 * (k : ℝ) * Real.sqrt (n : ℝ) * (ρ / q) ^ k * N) ^ 2 := hsq
        _ = 225 * (k : ℝ) ^ 2 * (n : ℝ) * (ρ / q) ^ (2 * k) * N ^ 2 := by
            have hnsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnpos)
            rw [mul_comm 2 k, pow_mul]
            linear_combination (225 * (k : ℝ) ^ 2 * ((ρ / q) ^ k) ^ 2 * N ^ 2) * hnsq
  · intro A B hzero
    by_cases hAB : A.card = 0 ∨ B.card = 0
    · rcases hAB with h0 | h0 <;> simp only [h0, Nat.cast_zero, zero_mul, mul_zero]
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (pow_nonneg (div_nonneg (le_of_lt hρpos) (le_of_lt hqpos)) _)) (sq_nonneg _)
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (pow_nonneg (div_nonneg (le_of_lt hρpos) (le_of_lt hqpos)) _)) (sq_nonneg _)
    · push Not at hAB
      set P : ℝ := (A.card : ℝ) * (B.card : ℝ)
      set N : ℝ := (Fintype.card V : ℝ)
      have hPpos : 0 < P := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAB.1))
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAB.2))
      have hsPpos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hPpos
      have hlow := (abs_le.mp (hmixAll.2.2.2.1 k hk hgirth A B)).1
      rw [hzero, Nat.cast_zero] at hlow
      have hle' : q ^ k * P / N ≤ 2 * ((k : ℝ) + 1) * ρ ^ k * Real.sqrt P := by
        have hqn : q ^ k ≤ (n : ℝ) * q ^ (k - 1) := by
          rw [← hqk_eq]
          exact mul_le_mul_of_nonneg_right (by simp only [q]; linarith)
            (pow_nonneg (le_of_lt hqpos) _)
        have : q ^ k * P / N ≤ (n : ℝ) * q ^ (k - 1) * (A.card : ℝ) * (B.card : ℝ) / N := by
          rw [mul_assoc ((n : ℝ) * q ^ (k - 1))]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hqn (le_of_lt hPpos)) (le_of_lt hNpos)
        linarith
      have hsqrt_le : Real.sqrt P ≤ 2 * ((k : ℝ) + 1) * (ρ / q) ^ k * N := by
        have hqkp : 0 < q ^ k := pow_pos hqpos k
        rw [div_le_iff₀ hNpos] at hle'
        have h1 : q ^ k * Real.sqrt P ≤ 2 * ((k : ℝ) + 1) * ρ ^ k * N :=
          le_of_mul_le_mul_right (show (q ^ k * Real.sqrt P) * Real.sqrt P ≤
            (2 * ((k : ℝ) + 1) * ρ ^ k * N) * Real.sqrt P by
              calc (q ^ k * Real.sqrt P) * Real.sqrt P = q ^ k * P := by
                    rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hPpos)]
                _ ≤ 2 * ((k : ℝ) + 1) * ρ ^ k * Real.sqrt P * N := hle'
                _ = (2 * ((k : ℝ) + 1) * ρ ^ k * N) * Real.sqrt P := by ring) hsPpos
        rw [div_pow, show 2 * ((k : ℝ) + 1) * (ρ ^ k / q ^ k) * N =
          (2 * ((k : ℝ) + 1) * ρ ^ k * N) / q ^ k by ring, le_div_iff₀ hqkp]
        linarith
      have hsq := pow_le_pow_left₀ (le_of_lt hsPpos) hsqrt_le 2
      rw [Real.sq_sqrt (le_of_lt hPpos)] at hsq
      calc P ≤ (2 * ((k : ℝ) + 1) * (ρ / q) ^ k * N) ^ 2 := hsq
        _ = 4 * ((k : ℝ) + 1) ^ 2 * (ρ / q) ^ (2 * k) * N ^ 2 := by
            rw [mul_comm 2 k, pow_mul]; ring

section

open Finset Matrix

private def p12_encodeBits : List Bool → ℕ
  | [] => 0
  | false :: t => 1 + 2 * p12_encodeBits t
  | true :: t => 2 + 2 * p12_encodeBits t

private lemma p12_encodeBits_lt : ∀ (l : List Bool) (L : ℕ),
    l.length ≤ L → p12_encodeBits l < 2 ^ (L + 1) - 1
  | [], L, _ => by
    have : 2 ≤ 2 ^ (L + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := L); omega
    simp only [p12_encodeBits]; omega
  | false :: t, 0, h => by simp at h
  | true :: t, 0, h => by simp at h
  | false :: t, L + 1, h => by
    have ih := p12_encodeBits_lt t L (by simpa using h)
    have hp : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := pow_succ' 2 (L + 1)
    simp only [p12_encodeBits]; omega
  | true :: t, L + 1, h => by
    have ih := p12_encodeBits_lt t L (by simpa using h)
    have hp : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := pow_succ' 2 (L + 1)
    simp only [p12_encodeBits]; omega

private lemma p12_encodeBits_inj : Function.Injective p12_encodeBits := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    rcases l₂ with _ | ⟨_ | _, t⟩
    · rfl
    · simp only [p12_encodeBits] at h; omega
    · simp only [p12_encodeBits] at h; omega
  | cons b₁ t₁ ih =>
    rintro (_ | ⟨b₂, t₂⟩) h
    · cases b₁ <;> simp [p12_encodeBits] at h
    · cases b₁ <;> cases b₂ <;> simp only [p12_encodeBits] at h
      · exact congrArg (List.cons false) (ih (by omega))
      · omega
      · omega
      · exact congrArg (List.cons true) (ih (by omega))

private lemma p12_terminal_symm {V : Type*} (G : SimpleGraph V) (k : ℕ) (A B : Finset V) :
    IsTerminalRect G k A B ↔ IsTerminalRect G k B A := by
  unfold IsTerminalRect
  simp_rw [SimpleGraph.dist_comm]
  exact and_comm

private lemma p12_terminal_mono {V : Type*} (G : SimpleGraph V) (k : ℕ)
    {A A' B B' : Finset V} (hA : A' ⊆ A) (hB : B' ⊆ B) (h : IsTerminalRect G k A B) :
    IsTerminalRect G k A' B' :=
  ⟨fun x hx => let ⟨x', ha, hd⟩ := h.1 x (hA hx); ⟨x', ha, fun y hy => hd y (hB hy)⟩,
   fun y hy => let ⟨y', ha, hd⟩ := h.2 y (hB hy); ⟨y', ha, fun x hx => hd x (hA hx)⟩⟩

private lemma p12_part_mono {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    ∀ (d m : ℕ) {A A' B B' : Finset V}, A' ⊆ A → B' ⊆ B →
      GraphDistPart G k d m A B → GraphDistPart G k d m A' B'
  | 0, _, _, _, _, _, hA, hB, h => p12_terminal_mono G k hA hB h
  | _ + 1, _, _, _, _, _, hA, hB, Or.inl h => Or.inl (p12_terminal_mono G k hA hB h)
  | d + 1, m, _, _, _, _, hA, hB, Or.inr ⟨f, hf⟩ =>
    Or.inr ⟨f, fun i => p12_part_mono G k d m hB
      (Finset.filter_subset_filter _ hA) (hf i)⟩

open scoped Classical in
private lemma p12_protocol_to_part {V : Type*} [Fintype V] (G : SimpleGraph V) (k d L : ℕ)
    (hadj : ∀ v : V, ∃ v' : V, G.Adj v v')
    (P : GraphDistProtocol V d L) (hsol : SolvesGraphDist G k P) :
    GraphDistPart G k d (2 ^ (L + 1) - 1) univ univ := by
  classical
  set m := 2 ^ (L + 1) - 1
  have hterm_of : ∀ (tr : List (List Bool)) (X Y : Finset V),
      (∀ x ∈ X, ∀ y ∈ Y, protocolTranscript P x y d = tr) →
      IsTerminalRect G k X Y := by
    intro tr X Y htr
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · by_cases hex : ∃ y ∈ Y, G.dist x y = k
      · rcases hex with ⟨y₀, hy₀, hd₀⟩
        refine ⟨P.outA x tr, ?_, fun y hy hd => ?_⟩
        · have hs := hsol x y₀ hd₀; dsimp only at hs; rw [htr x hx y₀ hy₀] at hs; exact hs.1
        · have hs := hsol x y hd; dsimp only at hs; rw [htr x hx y hy] at hs; exact hs.2.1
      · push Not at hex
        obtain ⟨x', hx'⟩ := hadj x
        exact ⟨x', hx', fun y hy hd => absurd hd (hex y hy)⟩
    · by_cases hex : ∃ x ∈ X, G.dist x y = k
      · rcases hex with ⟨x₀, hx₀, hd₀⟩
        refine ⟨P.outB y tr, ?_, fun x hx hd => ?_⟩
        · have hs := hsol x₀ y hd₀; dsimp only at hs; rw [htr x₀ hx₀ y hy] at hs; exact hs.2.2.1
        · have hs := hsol x y hd; dsimp only at hs; rw [htr x hx y hy] at hs; exact hs.2.2.2
      · push Not at hex
        obtain ⟨y', hy'⟩ := hadj y
        exact ⟨y', hy', fun x hx hd => absurd hd (hex x hx)⟩
  have haux : ∀ (s : ℕ), s ≤ d → ∀ (tr : List (List Bool)) (U W : Finset V),
      (∀ x y : V,
        (if (d - s) % 2 = 0 then x ∈ U ∧ y ∈ W else x ∈ W ∧ y ∈ U) →
        protocolTranscript P x y (d - s) = tr) →
      GraphDistPart G k s m U W := by
    intro s
    induction s with
    | zero =>
      intro _ tr U W htr
      rw [Nat.sub_zero] at htr
      by_cases hev : d % 2 = 0
      · exact hterm_of tr U W (fun x hx y hy => htr x y (by simp [hev, hx, hy]))
      · exact (p12_terminal_symm G k W U).mp
          (hterm_of tr W U (fun x hx y hy => htr x y (by simp [hev, hx, hy])))
    | succ s ih =>
      intro hs tr U W htr
      set r := d - (s + 1)
      have hrd : r < d := by omega
      have hsucc : d - s = r + 1 := by omega
      let enc : V → Fin m := fun v =>
        ⟨p12_encodeBits (P.send ⟨r, hrd⟩ v tr),
          p12_encodeBits_lt _ L (P.send_length_le ⟨r, hrd⟩ v tr)⟩
      refine Or.inr ⟨enc, fun i => ?_⟩
      by_cases hex : ∃ u₀ ∈ U, enc u₀ = i
      · rcases hex with ⟨u₀, _, hu₀⟩
        let msg := P.send ⟨r, hrd⟩ u₀ tr
        have hmsg : ∀ u : V, enc u = i → P.send ⟨r, hrd⟩ u tr = msg := fun u hu =>
          p12_encodeBits_inj (Fin.val_eq_of_eq (hu.trans hu₀.symm))
        refine ih (by omega) (tr ++ [msg]) W (U.filter (fun u => enc u = i)) (fun x y hxy => ?_)
        rw [hsucc]
        rw [hsucc] at hxy
        by_cases hev : r % 2 = 0
        · have hodd : (r + 1) % 2 ≠ 0 := by omega
          rw [if_neg hodd] at hxy
          rcases hxy with ⟨hxF, hyW⟩
          rcases Finset.mem_filter.mp hxF with ⟨hxU, hxE⟩
          have hprev : protocolTranscript P x y r = tr :=
            htr x y (by simp [r, hev, hxU, hyW])
          simp [protocolTranscript, hrd, hprev, hev, hmsg x hxE]
        · have hev' : (r + 1) % 2 = 0 := by omega
          rw [if_pos hev'] at hxy
          rcases hxy with ⟨hxW, hyF⟩
          rcases Finset.mem_filter.mp hyF with ⟨hyU, hyE⟩
          have hprev : protocolTranscript P x y r = tr :=
            htr x y (by simp [r, hev, hxW, hyU])
          simp [protocolTranscript, hrd, hprev, if_neg hev, hmsg y hyE]
      · push Not at hex
        have hemp : U.filter (fun u => enc u = i) = ∅ :=
          Finset.filter_eq_empty_iff.mpr hex
        rw [hemp]
        have hemp_term : IsTerminalRect G k W ∅ :=
          ⟨fun x _ => let ⟨x', hx'⟩ := hadj x; ⟨x', hx', fun _ hy => by simp at hy⟩,
           fun _ hy => by simp at hy⟩
        cases s with
        | zero => exact hemp_term
        | succ s' => exact Or.inl hemp_term
  exact haux d le_rfl [] univ univ (fun _ _ _ => by simp [protocolTranscript])

open scoped Classical in
private lemma p12_part_to_chop {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    ∀ (d m : ℕ) (A B : Finset V), 1 ≤ m →
      GraphDistPart G k d m A B → GraphDistChop G k d m A B
  | 0, _, _, _, _, h => h
  | d + 1, m, _, _, _, Or.inl h => Or.inl h
  | d + 1, m, A, B, hm, Or.inr ⟨f, hf⟩ => by
    classical
    have hsum : ∑ i : Fin m, (A.filter (fun x => f x = i)).card = A.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Finset.disjoint_left.mpr (fun x h1 h2 => by
          simp only [mem_filter] at h1 h2; exact hij (h1.2.symm.trans h2.2)))]
      congr 1; ext x; simp
    have hex : ∃ i : Fin m, A.card ≤ m * (A.filter (fun x => f x = i)).card := by
      by_contra hall
      push Not at hall
      have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hlt : ∑ i : Fin m, m * (A.filter (fun x => f x = i)).card <
          ∑ _i : Fin m, A.card :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hall i)
      rw [← Finset.mul_sum, hsum] at hlt
      simp at hlt
    rcases hex with ⟨i, hi⟩
    exact Or.inr ⟨A.filter (fun x => f x = i), Finset.filter_subset _ _, hi,
      fun B' hB' => p12_part_to_chop G k d m B' _ hm
        (p12_part_mono G k d m hB' (Subset.refl _) (hf i))⟩

open scoped Classical in
private noncomputable def p12_treeLeaves {V : Type*} :
    BinaryGraphProtocol V → Finset V → Finset V →
      List (Finset V × Finset V × (V → V) × (V → V))
  | .leaf outA outB, A, B => [(A, B, outA, outB)]
  | .alice bit l r, A, B =>
    p12_treeLeaves l (A.filter (fun x => bit x = false)) B ++
    p12_treeLeaves r (A.filter (fun x => bit x = true)) B
  | .bob bit l r, A, B =>
    p12_treeLeaves l A (B.filter (fun y => bit y = false)) ++
    p12_treeLeaves r A (B.filter (fun y => bit y = true))

open scoped Classical in
private lemma p12_treeLeaves_props {V : Type*} (T : BinaryGraphProtocol V) :
    ∀ (A B : Finset V),
      (p12_treeLeaves T A B).length ≤ 2 ^ T.depth ∧
      ((p12_treeLeaves T A B).map (fun q => q.1.card * q.2.1.card)).sum = A.card * B.card ∧
      (∀ q ∈ p12_treeLeaves T A B, ∀ x ∈ q.1, ∀ y ∈ q.2.1,
        T.eval x y = (q.2.2.1 x, q.2.2.2 y)) ∧
      (∀ (P : V × V → Prop) [DecidablePred P],
        ((A ×ˢ B).filter P).card =
          ((p12_treeLeaves T A B).map (fun q => ((q.1 ×ˢ q.2.1).filter P).card)).sum) := by
  classical
  induction T with
  | leaf outA outB =>
    intro A B
    simp [p12_treeLeaves, BinaryGraphProtocol.depth, BinaryGraphProtocol.eval]
  | alice bit l r ihl ihr =>
    intro A B
    set A0 := A.filter (fun x => bit x = false)
    set A1 := A.filter (fun x => bit x = true)
    have hcard : A0.card + A1.card = A.card := by
      have h := Finset.card_filter_add_card_filter_not (s := A) (fun x => bit x = false)
      have he : A.filter (fun x => ¬ bit x = false) = A1 := by ext x; simp [A1]
      rwa [he] at h
    rcases ihl A0 B with ⟨hl1, hl2, hl3, hl4⟩
    rcases ihr A1 B with ⟨hr1, hr2, hr3, hr4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [p12_treeLeaves, List.length_append, BinaryGraphProtocol.depth]
      have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hp : 2 ^ (1 + max l.depth r.depth) = 2 * 2 ^ max l.depth r.depth := by
        rw [pow_add, pow_one]
      linarith
    · simp only [p12_treeLeaves, List.map_append, List.sum_append]; rw [hl2, hr2]
      rw [← Nat.add_mul, hcard]
    · intro q hq x hx y hy
      simp only [p12_treeLeaves, List.mem_append] at hq
      rcases hq with hq | hq
      · have hsub : ∀ z ∈ q.1, bit z = false := by
          clear hl1 hl2 hl3 hl4 hr1 hr2 hr3 hr4 hcard
          have hmem : ∀ (S : BinaryGraphProtocol V) (U W : Finset V),
              ∀ q' ∈ p12_treeLeaves S U W, q'.1 ⊆ U := by
            intro S; induction S with
            | leaf _ _ =>
              intro U W q' hq'; simp only [p12_treeLeaves, List.mem_singleton] at hq'; rw [hq']
            | alice b s1 s2 i1 i2 =>
              intro U W q' hq'
              simp only [p12_treeLeaves, List.mem_append] at hq'
              rcases hq' with h | h
              · exact (i1 _ _ _ h).trans (Finset.filter_subset _ _)
              · exact (i2 _ _ _ h).trans (Finset.filter_subset _ _)
            | bob b s1 s2 i1 i2 =>
              intro U W q' hq'
              simp only [p12_treeLeaves, List.mem_append] at hq'
              exact hq'.elim (i1 _ _ _ ) (i2 _ _ _)
          exact fun z hz => (Finset.mem_filter.mp (hmem l A0 B q hq hz)).2
        simp [BinaryGraphProtocol.eval, hsub x hx, hl3 q hq x hx y hy]
      · have hmem : ∀ (S : BinaryGraphProtocol V) (U W : Finset V),
            ∀ q' ∈ p12_treeLeaves S U W, q'.1 ⊆ U := by
          intro S; induction S with
          | leaf _ _ =>
              intro U W q' hq'; simp only [p12_treeLeaves, List.mem_singleton] at hq'; rw [hq']
          | alice b s1 s2 i1 i2 =>
            intro U W q' hq'
            simp only [p12_treeLeaves, List.mem_append] at hq'
            exact hq'.elim (fun h => (i1 _ _ _ h).trans (Finset.filter_subset _ _))
              (fun h => (i2 _ _ _ h).trans (Finset.filter_subset _ _))
          | bob b s1 s2 i1 i2 =>
            intro U W q' hq'
            simp only [p12_treeLeaves, List.mem_append] at hq'
            exact hq'.elim (i1 _ _ _) (i2 _ _ _)
        have hbx : bit x = true := (Finset.mem_filter.mp (hmem r A1 B q hq hx)).2
        simp [BinaryGraphProtocol.eval, hbx, hr3 q hq x hx y hy]
    · intro P _
      simp only [p12_treeLeaves, List.map_append, List.sum_append]; rw [← hl4 P, ← hr4 P]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext ⟨x, y⟩
        simp only [mem_union, mem_filter, mem_product, A0, A1]
        cases bit x <;> tauto
      · refine Finset.disjoint_left.mpr (fun ⟨x, y⟩ h1 h2 => ?_)
        simp only [mem_filter, mem_product, A0, A1] at h1 h2
        rw [h1.1.1.2] at h2; exact Bool.false_ne_true h2.1.1.2
  | bob bit l r ihl ihr =>
    intro A B
    set B0 := B.filter (fun y => bit y = false)
    set B1 := B.filter (fun y => bit y = true)
    have hcard : B0.card + B1.card = B.card := by
      have h := Finset.card_filter_add_card_filter_not (s := B) (fun y => bit y = false)
      have he : B.filter (fun y => ¬ bit y = false) = B1 := by ext y; simp [B1]
      rwa [he] at h
    rcases ihl A B0 with ⟨hl1, hl2, hl3, hl4⟩
    rcases ihr A B1 with ⟨hr1, hr2, hr3, hr4⟩
    have hmem : ∀ (S : BinaryGraphProtocol V) (U W : Finset V),
        ∀ q' ∈ p12_treeLeaves S U W, q'.2.1 ⊆ W := by
      intro S; induction S with
      | leaf _ _ =>
              intro U W q' hq'; simp only [p12_treeLeaves, List.mem_singleton] at hq'; rw [hq']
      | alice b s1 s2 i1 i2 =>
        intro U W q' hq'
        simp only [p12_treeLeaves, List.mem_append] at hq'
        exact hq'.elim (i1 _ _ _) (i2 _ _ _)
      | bob b s1 s2 i1 i2 =>
        intro U W q' hq'
        simp only [p12_treeLeaves, List.mem_append] at hq'
        exact hq'.elim (fun h => (i1 _ _ _ h).trans (Finset.filter_subset _ _))
          (fun h => (i2 _ _ _ h).trans (Finset.filter_subset _ _))
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [p12_treeLeaves, List.length_append, BinaryGraphProtocol.depth]
      have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hp : 2 ^ (1 + max l.depth r.depth) = 2 * 2 ^ max l.depth r.depth := by
        rw [pow_add, pow_one]
      linarith
    · simp only [p12_treeLeaves, List.map_append, List.sum_append]; rw [hl2, hr2]
      rw [← Nat.mul_add, hcard]
    · intro q hq x hx y hy
      simp only [p12_treeLeaves, List.mem_append] at hq
      rcases hq with hq | hq
      · have hby : bit y = false := (Finset.mem_filter.mp (hmem l A B0 q hq hy)).2
        simp [BinaryGraphProtocol.eval, hby, hl3 q hq x hx y hy]
      · have hby : bit y = true := (Finset.mem_filter.mp (hmem r A B1 q hq hy)).2
        simp [BinaryGraphProtocol.eval, hby, hr3 q hq x hx y hy]
    · intro P _
      simp only [p12_treeLeaves, List.map_append, List.sum_append]; rw [← hl4 P, ← hr4 P]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext ⟨x, y⟩
        simp only [mem_union, mem_filter, mem_product, B0, B1]
        cases bit y <;> tauto
      · refine Finset.disjoint_left.mpr (fun ⟨x, y⟩ h1 h2 => ?_)
        simp only [mem_filter, mem_product, B0, B1] at h1 h2
        rw [h1.1.2.2] at h2; exact Bool.false_ne_true h2.1.2.2

end

open scoped Classical in
/-- Reduction from deterministic protocols through the partitioning game to the chopping game,
together with spectral lower bounds for `GraphDistChop`, Alice-first and Bob-first `d`-round
protocols, unbounded-round binary protocol trees, and asymmetric two-round protocols (where the
first-message Hoffman bound achieves a factor-of-two sharper exponent independent of `M_2`). -/
theorem spectral_chopping_and_protocol_lower_bounds
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (n k : ℕ) (Λ : ℝ)
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hreg : G.IsRegularOfDegree n) (hgirth : (2 * k : ℕ∞) < G.egirth)
    (hΛ : 2 * Real.sqrt ((n : ℝ) - 1) ≤ Λ) (hspec : HasSpectralBound G Λ) :
    let q : ℝ := (n : ℝ) - 1
    let ρ : ℝ := hashimotoRadius q Λ
    (∀ (d L : ℕ) (P : GraphDistProtocol V d L),
      SolvesGraphDist G k P →
        GraphDistPart G k d (2 ^ (L + 1) - 1) Finset.univ Finset.univ) ∧
    (∀ (d m : ℕ) (A B : Finset V), 1 ≤ m →
      GraphDistPart G k d m A B → GraphDistChop G k d m A B) ∧
    (∀ d m : ℕ, GraphDistChop G k d m Finset.univ Finset.univ →
      (q / ρ) ^ (2 * k) < 225 * (k : ℝ) ^ 2 * (m : ℝ) ^ d) ∧
    (∀ (d L : ℕ) (P : GraphDistProtocol V d L),
      (SolvesGraphDist G k P ∨ SolvesGraphDistBobFirst G k P) →
        (q / ρ) ^ (2 * k) < 225 * (k : ℝ) ^ 2 * ((2 : ℝ) ^ (L + 1) - 1) ^ d) ∧
    (∀ T : BinaryGraphProtocol V, SolvesBinaryGraphDist G k T →
      (q / ρ) ^ (2 * k) < 225 * (k : ℝ) ^ 2 * (2 : ℝ) ^ T.depth) ∧
    (∀ (M₁ M₂ : ℕ) (P : AsymTwoRoundProtocol V M₁ M₂), SolvesAsymTwoRound G k P →
      (q / ρ) ^ (2 * k) < (4 * (k : ℝ) + 2) * (M₁ : ℝ)) := by
  classical
  intro q ρ
  have hadj : ∀ v : V, ∃ v' : V, G.Adj v v' := fun v => by
    have hpos : 0 < (G.neighborFinset v).card := by
      rw [← SimpleGraph.degree, hreg v]; omega
    obtain ⟨v', hv'⟩ := Finset.card_pos.mp hpos
    exact ⟨v', (SimpleGraph.mem_neighborFinset _ _ _).mp hv'⟩
  have htwo := (terminal_rectangle_area_bounds G n k Λ hn hk hreg hgirth hΛ hspec).1
  have hmixAll := hashimoto_spectral_norm_and_mixing G n Λ hn hreg hΛ hspec
  have hnq : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hqpos : 0 < q := by simp only [q]; linarith
  have hρpos : 0 < ρ := lt_of_lt_of_le (Real.sqrt_pos.mpr hqpos) hmixAll.1.1
  have hNpos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : ∀ C : ℝ, (Fintype.card V : ℝ) ^ 2 <
      C * (ρ / q) ^ (2 * k) * (Fintype.card V : ℝ) ^ 2 → (q / ρ) ^ (2 * k) < C := by
    intro C hlt
    have h1 : 1 < C * (ρ / q) ^ (2 * k) := by
      have hN2 : 0 < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hNpos
      nlinarith
    have hpos : 0 < (q / ρ) ^ (2 * k) := pow_pos (div_pos hqpos hρpos) _
    have hmul : (ρ / q) ^ (2 * k) * (q / ρ) ^ (2 * k) = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ (ne_of_gt hqpos), div_self (ne_of_gt hρpos), one_pow]
    nlinarith
  have hchop : ∀ d m : ℕ, GraphDistChop G k d m Finset.univ Finset.univ →
      (q / ρ) ^ (2 * k) < 225 * (k : ℝ) ^ 2 * (m : ℝ) ^ d := by
    intro d m hch
    have hnot_univ : ¬ IsTerminalRect G k Finset.univ Finset.univ := by
      intro ht
      obtain ⟨x₀⟩ := ‹Nonempty V›
      obtain ⟨x', hx', hdx'⟩ := ht.1 x₀ (Finset.mem_univ x₀)
      have hpos : 1 < (G.neighborFinset x₀).card := by
        rw [← SimpleGraph.degree, hreg x₀]; omega
      obtain ⟨x'', hx'', hne⟩ := Finset.exists_mem_ne hpos x'
      have hadj'' : G.Adj x₀ x'' := (SimpleGraph.mem_neighborFinset _ _ _).mp hx''
      have hext : ∀ (r : ℕ) (u v : V), G.Adj u v →
          ∃ f : Fin (r + 2) → V, p12_isNBWalk G (r + 1) u (f ⟨r + 1, by omega⟩) f ∧ f 1 = v := by
        intro r
        induction r with
        | zero =>
          intro u v huv
          refine ⟨![u, v], ⟨rfl, rfl, fun i hi => ?_, fun i hi => by omega⟩, rfl⟩
          have : i = 0 := by omega
          subst this; exact huv
        | succ r ihr =>
          intro u v huv
          obtain ⟨f, hf, hf1⟩ := ihr u v huv
          set a := f ⟨r, by omega⟩
          set b := f ⟨r + 1, by omega⟩
          have hbp : 1 < (G.neighborFinset b).card := by
            rw [← SimpleGraph.degree, hreg b]; omega
          obtain ⟨c, hc, hca⟩ := Finset.exists_mem_ne hbp a
          have hbc : G.Adj b c := (SimpleGraph.mem_neighborFinset _ _ _).mp hc
          let g : Fin (r + 3) → V := Fin.snoc f c
          refine ⟨g, ⟨by simp [g, ← hf.1], by simp [g], ?_, ?_⟩, ?_⟩
          · intro i hi
            by_cases hir : i < r + 1
            · have e1 : g ⟨i, by omega⟩ = f ⟨i, by omega⟩ := by
                simp [g, Fin.snoc, show i < r + 2 by omega]
              have e2 : g ⟨i + 1, by omega⟩ = f ⟨i + 1, by omega⟩ := by
                simp [g, Fin.snoc, show i + 1 < r + 2 by omega]
              rw [e1, e2]; exact hf.2.2.1 i hir
            · have hi' : i = r + 1 := by omega
              subst hi'
              have e1 : g ⟨r + 1, by omega⟩ = b := by simp [g, Fin.snoc, b]
              have e2 : g ⟨r + 2, by omega⟩ = c := by simp [g, Fin.snoc]
              rw [e1, e2]; exact hbc
          · intro i hi
            by_cases hir : i + 2 ≤ r + 1
            · have e1 : g ⟨i + 2, by omega⟩ = f ⟨i + 2, by omega⟩ := by
                simp [g, Fin.snoc, show i + 2 < r + 2 by omega]
              have e2 : g ⟨i, by omega⟩ = f ⟨i, by omega⟩ := by
                simp [g, Fin.snoc, show i < r + 2 by omega]
              rw [e1, e2]; exact hf.2.2.2 i hir
            · have e1 : g ⟨i + 2, by omega⟩ = c := by
                have : (⟨i + 2, by omega⟩ : Fin (r + 3)) = ⟨r + 2, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [this]; simp [g, Fin.snoc]
              have e2 : g ⟨i, by omega⟩ = a := by
                have : (⟨i, by omega⟩ : Fin (r + 3)) = ⟨r, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [this]; simp [g, Fin.snoc, a]
              rw [e1, e2]; exact hca
          · have e1 : g 1 = f 1 := by
              have g1 : (1 : Fin (r + 3)) = ⟨1, by omega⟩ :=
                Fin.ext (by change 1 % (r + 3) = 1; rw [Nat.mod_eq_of_lt (by omega)])
              have f1 : (1 : Fin (r + 2)) = ⟨1, by omega⟩ :=
                Fin.ext (by change 1 % (r + 2) = 1; rw [Nat.mod_eq_of_lt (by omega)])
              rw [g1, f1]; simp only [g, Fin.snoc, show (1 : ℕ) < r + 2 by omega, ↓reduceDIte]
              exact congr_arg f (Fin.ext rfl)
            exact e1.trans hf1
      obtain ⟨f, hf, hf1⟩ := hext (k - 1) x₀ x'' hadj''
      have hkm : k - 1 + 1 = k := by omega
      let f' : Fin (k + 1) → V := fun t => f ⟨t.1, by omega⟩
      have hf' : p12_isNBWalk G k x₀ (f' ⟨k, Nat.lt_succ_self k⟩) f' :=
        ⟨hf.1, rfl, fun i hi => hf.2.2.1 i (by omega), fun i hi => hf.2.2.2 i (by omega)⟩
      set y := f' ⟨k, Nat.lt_succ_self k⟩
      have hdy : G.dist x₀ y = k := p12_dist_eq_of_nbWalk G hgirth le_rfl hf'
      have hdy'' : G.dist x'' y = k - 1 := by
        let g : Fin ((k - 1) + 1) → V := fun t => f' ⟨t.1 + 1, by omega⟩
        have h1f : f 1 = f ⟨1, by omega⟩ :=
          congrArg f (Fin.ext (by change 1 % (k - 1 + 2) = 1; rw [Nat.mod_eq_of_lt (by omega)]))
        have hg : p12_isNBWalk G (k - 1) x'' y g :=
          ⟨h1f.symm.trans hf1, congrArg f (Fin.ext (by dsimp only; omega)),
            fun i hi => hf'.2.2.1 (i + 1) (by omega),
            fun i hi => hf'.2.2.2 (i + 1) (by omega)⟩
        exact p12_dist_eq_of_nbWalk G hgirth (by omega) hg
      have huniq :=
        ((hashimoto_five_term_and_bass_ihara.1 V G n hreg).2.2.2 k hk (by omega) hgirth).2.1
      obtain ⟨z, _, hz⟩ := huniq x₀ y hdy
      exact hne ((hz x'' ⟨hadj'', hdy''⟩).trans (hz x' ⟨hx', hdx' y (Finset.mem_univ y) hdy⟩).symm)
    rcases eq_or_ne m 0 with rfl | hm0
    · cases d with
      | zero => exact absurd hch hnot_univ
      | succ d' =>
        rcases hch with ht | ⟨A', _, hcard, _⟩
        · exact absurd ht hnot_univ
        · simp only [zero_mul, Finset.card_univ] at hcard
          exact absurd hcard (not_le_of_gt Fintype.card_pos)
    · have hrec' : ∀ (r : ℕ) (A B : Finset V), A.Nonempty → B.Nonempty →
          GraphDistChop G k r m A B →
          (A.card : ℝ) * (B.card : ℝ) <
            225 * (k : ℝ) ^ 2 * (m : ℝ) ^ r * (ρ / q) ^ (2 * k) * (Fintype.card V : ℝ) ^ 2 := by
        intro r
        induction r with
        | zero => intro A B hA hB h; simpa using htwo A B hA hB h
        | succ r ih =>
          intro A B hA hB h
          rcases h with ht | ⟨A', _, hcard, hnext⟩
          · have hb := htwo A B hA hB ht
            have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ (r + 1) :=
              one_le_pow₀ (by exact_mod_cast (show 1 ≤ m by omega))
            have hnn : 0 ≤ 225 * (k : ℝ) ^ 2 * (ρ / q) ^ (2 * k) * (Fintype.card V : ℝ) ^ 2 :=
              le_of_lt (lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hb)
            calc (A.card : ℝ) * (B.card : ℝ)
                < 1 * (225 * (k : ℝ) ^ 2 * (ρ / q) ^ (2 * k) * (Fintype.card V : ℝ) ^ 2) := by
                  simpa using hb
              _ ≤ (m : ℝ) ^ (r + 1) *
                    (225 * (k : ℝ) ^ 2 * (ρ / q) ^ (2 * k) * (Fintype.card V : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_right hm1 hnn
              _ = 225 * (k : ℝ) ^ 2 * (m : ℝ) ^ (r + 1) *
                    (ρ / q) ^ (2 * k) * (Fintype.card V : ℝ) ^ 2 := by ring
          · have hA'pos : 0 < m * A'.card := lt_of_lt_of_le hA.card_pos hcard
            have hA'ne : A'.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left hA'pos)
            have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            have hih := ih B A' hB hA'ne (hnext B (Finset.Subset.refl B))
            have hcr : (A.card : ℝ) ≤ (m : ℝ) * (A'.card : ℝ) := by exact_mod_cast hcard
            calc (A.card : ℝ) * (B.card : ℝ)
                ≤ ((m : ℝ) * (A'.card : ℝ)) * (B.card : ℝ) :=
                  mul_le_mul_of_nonneg_right hcr (Nat.cast_nonneg _)
              _ = (m : ℝ) * ((B.card : ℝ) * (A'.card : ℝ)) := by ring
              _ < (m : ℝ) * (225 * (k : ℝ) ^ 2 * (m : ℝ) ^ r *
                    (ρ / q) ^ (2 * k) * (Fintype.card V : ℝ) ^ 2) :=
                  mul_lt_mul_of_pos_left hih hmpos
              _ = 225 * (k : ℝ) ^ 2 * (m : ℝ) ^ (r + 1) *
                    (ρ / q) ^ (2 * k) * (Fintype.card V : ℝ) ^ 2 := by
                  rw [pow_succ']; ring
      have hu := hrec' d Finset.univ Finset.univ Finset.univ_nonempty Finset.univ_nonempty hch
      simp only [Finset.card_univ, ← sq] at hu
      exact hinv _ hu
  refine ⟨fun d L P hP => p12_protocol_to_part G k d L hadj P hP,
    p12_part_to_chop G k, hchop, ?_, ?_, ?_⟩
  · intro d L P hP
    have hm1 : 1 ≤ 2 ^ (L + 1) - 1 := by
      have : 2 ≤ 2 ^ (L + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := L); omega
      omega
    have hcast : ((2 ^ (L + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (L + 1) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rcases hP with hA | hB
    · have hc := p12_part_to_chop G k d (2 ^ (L + 1) - 1) Finset.univ Finset.univ hm1
        (p12_protocol_to_part G k d L hadj P hA)
      simpa [hcast] using hchop d (2 ^ (L + 1) - 1) hc
    · let P' : GraphDistProtocol V d L := ⟨P.send, P.send_length_le, P.outB, P.outA⟩
      have hA' : SolvesGraphDist G k P' := by
        have htr : ∀ x y r, protocolTranscript P' x y r = protocolTranscript P x y r := by
          intro x y r; induction r with
          | zero => rfl
          | succ r ihr => simp only [protocolTranscript, ihr]; rfl
        intro x y hxy
        have hyx : G.dist y x = k := by rwa [SimpleGraph.dist_comm]
        rcases hB y x hyx with ⟨h1, h2, h3, h4⟩
        dsimp only; rw [htr x y d]
        exact ⟨h3, h4, h1, h2⟩
      have hc := p12_part_to_chop G k d (2 ^ (L + 1) - 1) Finset.univ Finset.univ hm1
        (p12_protocol_to_part G k d L hadj P' hA')
      simpa [hcast] using hchop d (2 ^ (L + 1) - 1) hc
  · intro T hT
    rcases p12_treeLeaves_props T Finset.univ Finset.univ with ⟨hlen, hsum, heval, _⟩
    set L := p12_treeLeaves T Finset.univ Finset.univ
    set B0 : ℝ := 225 * (k : ℝ) ^ 2 * (ρ / q) ^ (2 * k) * (Fintype.card V : ℝ) ^ 2
    have hB0 : 0 < B0 := mul_pos (mul_pos (mul_pos (by norm_num)
      (sq_pos_of_pos (Nat.cast_pos.mpr (by omega)))) (pow_pos (div_pos hρpos hqpos) _))
      (sq_pos_of_pos hNpos)
    have hleaf : ∀ r ∈ L, r.1.Nonempty → r.2.1.Nonempty →
        (r.1.card : ℝ) * (r.2.1.card : ℝ) < B0 := by
      intro r hr h1 h2
      refine htwo r.1 r.2.1 h1 h2 ⟨fun x hx => ?_, fun y hy => ?_⟩
      · by_cases hex : ∃ y ∈ r.2.1, G.dist x y = k
        · rcases hex with ⟨y₀, hy₀, hd₀⟩
          refine ⟨r.2.2.1 x, ?_, fun y hy hd => ?_⟩
          · have hs := hT x y₀ hd₀; rw [heval r hr x hx y₀ hy₀] at hs; exact hs.1
          · have hs := hT x y hd; rw [heval r hr x hx y hy] at hs; exact hs.2.1
        · push Not at hex
          obtain ⟨x', hx'⟩ := hadj x
          exact ⟨x', hx', fun y hy hd => absurd hd (hex y hy)⟩
      · by_cases hex : ∃ x ∈ r.1, G.dist x y = k
        · rcases hex with ⟨x₀, hx₀, hd₀⟩
          refine ⟨r.2.2.2 y, ?_, fun x hx hd => ?_⟩
          · have hs := hT x₀ y hd₀; rw [heval r hr x₀ hx₀ y hy] at hs; exact hs.2.2.1
          · have hs := hT x y hd; rw [heval r hr x hx y hy] at hs; exact hs.2.2.2
        · push Not at hex
          obtain ⟨y', hy'⟩ := hadj y
          exact ⟨y', hy', fun x hx hd => absurd hd (hex x hx)⟩
    have hsum_pos : 0 < (L.map (fun r => r.1.card * r.2.1.card)).sum := by
      rw [hsum, Finset.card_univ]; exact Nat.mul_pos Fintype.card_pos Fintype.card_pos
    have hlist_lt : ∀ (xs : List (Finset V × Finset V × (V → V) × (V → V))),
        (∀ r ∈ xs, r.1.Nonempty → r.2.1.Nonempty → (r.1.card : ℝ) * (r.2.1.card : ℝ) < B0) →
        0 < (xs.map (fun r => r.1.card * r.2.1.card)).sum →
        (((xs.map (fun r => r.1.card * r.2.1.card)).sum : ℕ) : ℝ) < (xs.length : ℝ) * B0 := by
      intro xs
      induction xs with
      | nil => simp
      | cons r rs ihr =>
        intro hall hpos
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        by_cases hr0 : r.1.card * r.2.1.card = 0
        · have hpos' : 0 < (rs.map (fun x => x.1.card * x.2.1.card)).sum := by
            simp only [List.map_cons, List.sum_cons, hr0, zero_add] at hpos; exact hpos
          have hsub := ihr (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hpos'
          rw [hr0, Nat.cast_zero, zero_add]
          linarith
        · have hmp : 0 < r.1.card * r.2.1.card := Nat.pos_of_ne_zero hr0
          have hr1 : r.1.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_right hmp)
          have hr2 : r.2.1.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left hmp)
          have hlt1 : ((r.1.card * r.2.1.card : ℕ) : ℝ) < B0 := by
            simpa using hall r (List.mem_cons_self ..) hr1 hr2
          have hle2 : (((rs.map (fun x => x.1.card * x.2.1.card)).sum : ℕ) : ℝ) ≤
              (rs.length : ℝ) * B0 := by
            by_cases hrs0 : (rs.map (fun x => x.1.card * x.2.1.card)).sum = 0
            · rw [hrs0, Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hB0)
            · exact le_of_lt (ihr (fun x hx => hall x (List.mem_cons_of_mem _ hx))
                (Nat.pos_of_ne_zero hrs0))
          linarith
    have htot := hlist_lt L hleaf hsum_pos
    rw [hsum, Finset.card_univ] at htot
    have hlen' : (L.length : ℝ) ≤ (2 : ℝ) ^ T.depth := by exact_mod_cast hlen
    have hfin : (Fintype.card V : ℝ) ^ 2 <
        (225 * (k : ℝ) ^ 2 * (2 : ℝ) ^ T.depth) * (ρ / q) ^ (2 * k) *
          (Fintype.card V : ℝ) ^ 2 := by
      calc (Fintype.card V : ℝ) ^ 2
          = (((Fintype.card V * Fintype.card V : ℕ) : ℝ)) := by push_cast; ring
        _ < (L.length : ℝ) * B0 := htot
        _ ≤ (2 : ℝ) ^ T.depth * B0 := mul_le_mul_of_nonneg_right hlen' (le_of_lt hB0)
        _ = (225 * (k : ℝ) ^ 2 * (2 : ℝ) ^ T.depth) * (ρ / q) ^ (2 * k) *
              (Fintype.card V : ℝ) ^ 2 := by simp only [B0]; ring
    exact hinv _ hfin
  · intro M₁ M₂ P hP
    obtain ⟨x₀⟩ := ‹Nonempty V›
    have hM1ne : Nonempty (Fin M₁) := ⟨P.msgA x₀⟩
    have hsum : ∑ a : Fin M₁, (Finset.univ.filter (fun x : V => P.msgA x = a)).card =
        Fintype.card V := by
      rw [← Finset.card_biUnion (fun a _ b _ hab =>
        Finset.disjoint_left.mpr (fun x h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2; exact hab (h1.2.symm.trans h2.2)))]
      have : Finset.univ.biUnion (fun a : Fin M₁ =>
          Finset.univ.filter (fun x : V => P.msgA x = a)) = Finset.univ := by
        ext x; simp
      rw [this, Finset.card_univ]
    have hex : ∃ a : Fin M₁,
        Fintype.card V ≤ M₁ * (Finset.univ.filter (fun x : V => P.msgA x = a)).card := by
      by_contra hall; push Not at hall
      have hlt : ∑ a : Fin M₁, M₁ * (Finset.univ.filter (fun x : V => P.msgA x = a)).card <
          ∑ _a : Fin M₁, Fintype.card V :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => hall a)
      rw [← Finset.mul_sum, hsum] at hlt; simp at hlt
    rcases hex with ⟨a, ha⟩
    set C := Finset.univ.filter (fun x : V => P.msgA x = a)
    have hCpos : 0 < C.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le Fintype.card_pos ha)
    let M := Polynomial.aeval (graphAdjMatrix G) (sphericalChebB (n : ℝ) (2 * k))
    have hproj := (hashimoto_five_term_and_bass_ihara.1 V G n hreg).2.2.1 (2 * k) (by omega)
    have hzero : C.sum (fun z₁ => C.sum (fun z₂ => M z₁ z₂)) = 0 := by
      refine Finset.sum_eq_zero (fun z₁ hz₁ => Finset.sum_eq_zero (fun z₂ hz₂ => ?_))
      have h1 : M z₁ z₂ = ((Finset.univ.filter (p12_isNBWalk G (2 * k) z₁ z₂)).card : ℝ) := by
        dsimp only [M]; rw [← hproj, Matrix.mul_assoc]
        exact p12_proj_counts_nbWalks G (2 * k) (by omega) z₁ z₂
      rw [h1, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ hf
      set y := f ⟨k, by omega⟩
      have huniq :=
        ((hashimoto_five_term_and_bass_ihara.1 V G n hreg).2.2.2 k hk (by omega) hgirth).2.1
      let g₁ : Fin (k + 1) → V := fun t => f ⟨k - t.1, by omega⟩
      have hg₁ : p12_isNBWalk G k y z₁ g₁ := by
        refine ⟨by simp [g₁, y], by simpa [g₁] using hf.1, ?_, ?_⟩
        · intro i hi
          have ha := (hf.2.2.1 (k - 1 - i) (by omega)).symm
          have e1 : (⟨k - 1 - i + 1, by omega⟩ : Fin (2 * k + 1)) = ⟨k - i, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have e2 : (⟨k - 1 - i, by omega⟩ : Fin (2 * k + 1)) = ⟨k - (i + 1), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [e1, e2] at ha
        · intro i hi heq
          apply hf.2.2.2 (k - (i + 2)) (by omega)
          have e1 : (⟨k - (i + 2) + 2, by omega⟩ : Fin (2 * k + 1)) = ⟨k - i, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [e1]; exact heq.symm
      let g₂ : Fin (k + 1) → V := fun t => f ⟨k + t.1, by omega⟩
      have hg₂ : p12_isNBWalk G k y z₂ g₂ := by
        refine ⟨by simp [g₂, y], ?_, ?_, ?_⟩
        · exact (congrArg f (Fin.ext (by dsimp only; omega))).trans hf.2.1
        · intro i hi; simpa [g₂, Nat.add_assoc] using hf.2.2.1 (k + i) (by omega)
        · intro i hi; simpa [g₂, Nat.add_assoc] using hf.2.2.2 (k + i) (by omega)
      have hd1 : G.dist z₁ y = k := by
        rw [SimpleGraph.dist_comm]; exact p12_dist_eq_of_nbWalk G hgirth le_rfl hg₁
      have hd2 : G.dist z₂ y = k := by
        rw [SimpleGraph.dist_comm]; exact p12_dist_eq_of_nbWalk G hgirth le_rfl hg₂
      have hstep : ∀ (z : V) (g : Fin (k + 1) → V), p12_isNBWalk G k y z g →
          G.Adj y (g 1) ∧ G.dist (g 1) z = k - 1 := by
        intro z g hg
        have h1eq : (⟨0 + 1, by omega⟩ : Fin (k + 1)) = 1 :=
          Fin.ext (by change 1 = 1 % (k + 1); rw [Nat.mod_eq_of_lt (by omega)])
        refine ⟨by have h0 := hg.2.2.1 0 (by omega)
                   rwa [show g ⟨0, by omega⟩ = y from hg.1, h1eq] at h0, ?_⟩
        let g' : Fin ((k - 1) + 1) → V := fun t => g ⟨t.1 + 1, by omega⟩
        have hg' : p12_isNBWalk G (k - 1) (g 1) z g' :=
          ⟨congrArg g h1eq, (congrArg g (Fin.ext (by dsimp only; omega))).trans hg.2.1,
            fun i hi => by
              have ha := hg.2.2.1 (i + 1) (by omega)
              have e2 : (⟨i + 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨i + 1 + 1, by omega⟩ := rfl
              exact ha,
            fun i hi => hg.2.2.2 (i + 1) (by omega)⟩
        exact p12_dist_eq_of_nbWalk G hgirth (by omega) hg'
      have ha1 : P.msgA z₁ = a := (Finset.mem_filter.mp hz₁).2
      have ha2 : P.msgA z₂ = a := (Finset.mem_filter.mp hz₂).2
      have hs1 := hP z₁ y hd1; rw [ha1] at hs1
      have hs2 := hP z₂ y hd2; rw [ha2] at hs2
      obtain ⟨u₁, _, hu₁⟩ := huniq y z₁ (by rwa [SimpleGraph.dist_comm])
      obtain ⟨u₂, _, hu₂⟩ := huniq y z₂ (by rwa [SimpleGraph.dist_comm])
      have he1 : g₁ 1 = P.outB y a :=
        (hu₁ (g₁ 1) (hstep z₁ g₁ hg₁)).trans (hu₁ (P.outB y a) ⟨hs1.2.2.1, hs1.2.2.2⟩).symm
      have he2 : g₂ 1 = P.outB y a :=
        (hu₂ (g₂ 1) (hstep z₂ g₂ hg₂)).trans (hu₂ (P.outB y a) ⟨hs2.2.2.1, hs2.2.2.2⟩).symm
      have h1eq : (1 : Fin (k + 1)) = ⟨1, by omega⟩ :=
        Fin.ext (by change 1 % (k + 1) = 1; rw [Nat.mod_eq_of_lt (by omega)])
      have hfk : f ⟨k + 1, by omega⟩ = f ⟨k - 1, by omega⟩ := by
        have a1 : g₁ 1 = f ⟨k - 1, by omega⟩ := by dsimp only [g₁]; rw [h1eq]
        have a2 : g₂ 1 = f ⟨k + 1, by omega⟩ := by dsimp only [g₂]; rw [h1eq]
        exact a2.symm.trans (he2.trans (he1.symm.trans a1))
      apply hf.2.2.2 (k - 1) (by omega)
      exact (congrArg f (Fin.ext (by dsimp only; omega))).trans hfk
    have hrow : M.mulVec (fun _ => 1) = fun _ => (n : ℝ) * q ^ (2 * k - 1) := by
      rw [p12_aeval_mulVec_ones G n hreg, p12_chebB_eval_deg (n : ℝ) (2 * k) (by omega)]
    have hMsym : M.transpose = M := by
      have hAsym : (graphAdjMatrix G).transpose = graphAdjMatrix G := by
        ext x y; simp [graphAdjMatrix, SimpleGraph.adj_comm]
      have hpsym : ∀ p : Polynomial ℝ, (Polynomial.aeval (graphAdjMatrix G) p).transpose =
          Polynomial.aeval (graphAdjMatrix G) p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | monomial r c =>
          simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
            Matrix.transpose_pow, hAsym]
      exact hpsym _
    have hmix := p12_general_mixing M ((n : ℝ) * q ^ (2 * k - 1))
      (2 * (((2 * k : ℕ) : ℝ) + 1) * ρ ^ (2 * k))
      (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)])
        (pow_nonneg (le_of_lt hρpos) _))
      hrow (by rw [hMsym]; exact hrow) (hmixAll.2.1 (2 * k) (by omega)) C C
    rw [hzero, Real.sqrt_mul_self (Nat.cast_nonneg _)] at hmix
    have hlow := (abs_le.mp hmix).1
    have hCr : 0 < (C.card : ℝ) := Nat.cast_pos.mpr hCpos
    have hqlt : q ^ (2 * k) < (n : ℝ) * q ^ (2 * k - 1) := by
      have : q ^ (2 * k) = q * q ^ (2 * k - 1) := by
        rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
      rw [this]
      exact mul_lt_mul_of_pos_right (by simp only [q]; linarith) (pow_pos hqpos _)
    have hlt1 : q ^ (2 * k) * (C.card : ℝ) / (Fintype.card V : ℝ) <
        (4 * (k : ℝ) + 2) * ρ ^ (2 * k) := by
      have h1 : q ^ (2 * k) * (C.card : ℝ) * (C.card : ℝ) / (Fintype.card V : ℝ) <
          (n : ℝ) * q ^ (2 * k - 1) * (C.card : ℝ) * (C.card : ℝ) / (Fintype.card V : ℝ) :=
        div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hqlt hCr) hCr) hNpos
      have h2 : (n : ℝ) * q ^ (2 * k - 1) * (C.card : ℝ) * (C.card : ℝ) / (Fintype.card V : ℝ) ≤
          (4 * (k : ℝ) + 2) * ρ ^ (2 * k) * (C.card : ℝ) := by
        have : 2 * (((2 * k : ℕ) : ℝ) + 1) = 4 * (k : ℝ) + 2 := by push_cast; ring
        rw [this] at hlow; linarith
      have h3 : q ^ (2 * k) * (C.card : ℝ) / (Fintype.card V : ℝ) * (C.card : ℝ) <
          (4 * (k : ℝ) + 2) * ρ ^ (2 * k) * (C.card : ℝ) := by
        have : q ^ (2 * k) * (C.card : ℝ) / (Fintype.card V : ℝ) * (C.card : ℝ) =
            q ^ (2 * k) * (C.card : ℝ) * (C.card : ℝ) / (Fintype.card V : ℝ) := by ring
        linarith
      exact lt_of_mul_lt_mul_right h3 (le_of_lt hCr)
    have har : (Fintype.card V : ℝ) ≤ (M₁ : ℝ) * (C.card : ℝ) := by exact_mod_cast ha
    have hM1p : 0 < (M₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right
      (lt_of_lt_of_le Fintype.card_pos ha))
    have hdiv : 1 / (M₁ : ℝ) ≤ (C.card : ℝ) / (Fintype.card V : ℝ) := by
      rw [div_le_div_iff₀ hM1p hNpos]; linarith
    have hlt2 : q ^ (2 * k) * (1 / (M₁ : ℝ)) < (4 * (k : ℝ) + 2) * ρ ^ (2 * k) :=
      calc q ^ (2 * k) * (1 / (M₁ : ℝ))
          ≤ q ^ (2 * k) * ((C.card : ℝ) / (Fintype.card V : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv (pow_nonneg (le_of_lt hqpos) _)
        _ = q ^ (2 * k) * (C.card : ℝ) / (Fintype.card V : ℝ) := (mul_div_assoc _ _ _).symm
        _ < (4 * (k : ℝ) + 2) * ρ ^ (2 * k) := hlt1
    rw [div_pow, div_lt_iff₀ (pow_pos hρpos _)]
    rw [mul_one_div, div_lt_iff₀ hM1p] at hlt2
    linarith

open scoped Classical in
/-- Uniform distance-`k` distributional accuracy upper bound for deterministic binary protocol
trees, Yao public-coin randomized worst-case error-`eps` lower bound, and nondeterministic terminal
rectangle-cover lower bound. -/
theorem distributional_randomized_and_nondeterministic_bounds
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (n k : ℕ) (Λ : ℝ)
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hreg : G.IsRegularOfDegree n) (hgirth : (2 * k : ℕ∞) < G.egirth)
    (hΛ : 2 * Real.sqrt ((n : ℝ) - 1) ≤ Λ) (hspec : HasSpectralBound G Λ) :
    let q : ℝ := (n : ℝ) - 1
    let ρ : ℝ := hashimotoRadius q Λ
    (∀ T : BinaryGraphProtocol V,
      (((Finset.univ.filter (fun p : V × V =>
          G.dist p.1 p.2 = k ∧
            IsValidDistOutput G k p.1 p.2 (T.eval p.1 p.2).1 (T.eval p.1 p.2).2)).card : ℝ)) ≤
        (1 / (n : ℝ) ^ 2 +
            11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ T.depth) * (ρ / q) ^ k) *
          (distPairsCard G k Finset.univ Finset.univ : ℝ)) ∧
    (∀ (C : ℕ) (ε : ℝ) (Ω : Type*) [Fintype Ω] [Nonempty Ω]
        (R : Ω → BinaryGraphProtocol V),
      0 < 1 - ε - 1 / (n : ℝ) ^ 2 →
      SolvesPublicCoinGraphDist G k C ε R →
        ((1 - ε - 1 / (n : ℝ) ^ 2) / (11 * (k : ℝ))) ^ 2 * (q / ρ) ^ (2 * k) ≤
          (2 : ℝ) ^ C) ∧
    (∀ R : ℕ, HasTerminalRectCover G k R →
      (q / ρ) ^ (2 * k) < 225 * (k : ℝ) ^ 2 * (R : ℝ)) := by
  classical
  intro q ρ
  have hmixAll := hashimoto_spectral_norm_and_mixing G n Λ hn hreg hΛ hspec
  have hnq : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hq : 2 ≤ q := by simp only [q]; linarith
  have hqpos : 0 < q := by linarith
  have hρpos : 0 < ρ := lt_of_lt_of_le (Real.sqrt_pos.mpr hqpos) hmixAll.1.1
  set N : ℝ := (Fintype.card V : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have htot_eq : (distPairsCard G k Finset.univ Finset.univ : ℝ) =
      (n : ℝ) * q ^ (k - 1) * N := by
    have hsph :=
      ((hashimoto_five_term_and_bass_ihara.1 V G n hreg).2.2.2 k hk (by omega) hgirth).2.2.1
    have hcard : distPairsCard G k Finset.univ Finset.univ =
        Fintype.card V * (n * (n - 1) ^ (k - 1)) := by
      unfold distPairsCard
      rw [Finset.card_filter, Finset.sum_product]
      have : ∀ x : V, (∑ y : V, if G.dist x y = k then 1 else 0) = n * (n - 1) ^ (k - 1) :=
        fun x => by rw [← Finset.card_filter]; exact hsph x
      simp [this]
    rw [hcard]
    push_cast
    have hn1 : ((n - 1 : ℕ) : ℝ) = q := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hn1]; ring
  have htot_pos : 0 < (distPairsCard G k Finset.univ Finset.univ : ℝ) := by
    rw [htot_eq]; exact mul_pos (mul_pos hnpos (pow_pos hqpos _)) hNpos
  have hqk_eq : q * q ^ (k - 1) = q ^ k := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hdist : ∀ T : BinaryGraphProtocol V,
      (((Finset.univ.filter (fun p : V × V =>
          G.dist p.1 p.2 = k ∧
            IsValidDistOutput G k p.1 p.2 (T.eval p.1 p.2).1 (T.eval p.1 p.2).2)).card : ℝ)) ≤
        (1 / (n : ℝ) ^ 2 +
            11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ T.depth) * (ρ / q) ^ k) *
          (distPairsCard G k Finset.univ Finset.univ : ℝ) := by
    intro T
    rcases p12_treeLeaves_props T Finset.univ Finset.univ with ⟨hlen, hsum, heval, hpart⟩
    set L := p12_treeLeaves T Finset.univ Finset.univ
    let good : V × V → Prop := fun p =>
      G.dist p.1 p.2 = k ∧ IsValidDistOutput G k p.1 p.2 (T.eval p.1 p.2).1 (T.eval p.1 p.2).2
    have huniv : (Finset.univ : Finset (V × V)) = Finset.univ ×ˢ Finset.univ := by ext; simp
    have hleaf_le : ∀ r ∈ L, (((r.1 ×ˢ r.2.1).filter good).card : ℝ) ≤
        q ^ (k - 1) / ((n : ℝ) * N) * ((r.1.card * r.2.1.card : ℕ) : ℝ) +
        11 * (k : ℝ) * ρ ^ k * Real.sqrt ((r.1.card * r.2.1.card : ℕ) : ℝ) := by
      intro r hr
      let A' := r.1.filter (fun x => G.Adj x (r.2.2.1 x))
      let B' := r.2.1.filter (fun y => G.Adj y (r.2.2.2 y))
      obtain ⟨S_A, S_B, hcA, hcB, hle⟩ := p12_solved_le_hashimoto_sum G n k hn hk hreg hgirth
        A' B' r.2.2.1 r.2.2.2 (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun y hy => (Finset.mem_filter.mp hy).2)
      have hsub : (r.1 ×ˢ r.2.1).filter good ⊆ (A' ×ˢ B').filter (fun p : V × V =>
          G.dist p.1 p.2 = k ∧ G.dist (r.2.2.1 p.1) p.2 = k - 1 ∧
            G.dist (r.2.2.2 p.2) p.1 = k - 1) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hAB, hd, hv⟩
        rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
        rw [heval r hr p.1 hA p.2 hB] at hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hA, hv.1⟩, Finset.mem_filter.mpr ⟨hB, hv.2.2.1⟩⟩,
          hd, hv.2.1, hv.2.2.2⟩
      have hmix := (abs_le.mp (hmixAll.2.2.2.2 k hk S_A S_B)).2
      rw [hcA, hcB] at hmix
      have hprod : (A'.card : ℝ) * (B'.card : ℝ) ≤ ((r.1.card * r.2.1.card : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
      have hcard_le : (((r.1 ×ˢ r.2.1).filter good).card : ℝ) ≤
          (((A' ×ˢ B').filter (fun p : V × V =>
            G.dist p.1 p.2 = k ∧ G.dist (r.2.2.1 p.1) p.2 = k - 1 ∧
              G.dist (r.2.2.2 p.2) p.1 = k - 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hm1 : q ^ (k - 1) * (A'.card : ℝ) * (B'.card : ℝ) / ((n : ℝ) * N) ≤
          q ^ (k - 1) / ((n : ℝ) * N) * ((r.1.card * r.2.1.card : ℕ) : ℝ) := by
        rw [show q ^ (k - 1) * (A'.card : ℝ) * (B'.card : ℝ) / ((n : ℝ) * N) =
          q ^ (k - 1) / ((n : ℝ) * N) * ((A'.card : ℝ) * (B'.card : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left hprod
          (div_nonneg (pow_nonneg (le_of_lt hqpos) _) (le_of_lt (mul_pos hnpos hNpos)))
      have hm2 : 11 * (k : ℝ) * ρ ^ k * Real.sqrt ((A'.card : ℝ) * (B'.card : ℝ)) ≤
          11 * (k : ℝ) * ρ ^ k * Real.sqrt ((r.1.card * r.2.1.card : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod)
          (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k))
            (pow_nonneg (le_of_lt hρpos) k))
      linarith
    let idx := Finset.range L.length
    have hlist_sum : ∀ (xs : List (Finset V × Finset V × (V → V) × (V → V)))
        (f : Finset V × Finset V × (V → V) × (V → V) → ℝ),
        (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
      intro xs f; induction xs with
      | nil => simp
      | cons a as ih =>
        refine Eq.trans ?_
          (Fin.sum_univ_succ (fun i : Fin (a :: as).length => f ((a :: as).get i))).symm
        rw [List.map_cons, List.sum_cons, ih]
        rfl
    have hcs : ∑ i : Fin L.length,
        Real.sqrt (((L.get i).1.card * (L.get i).2.1.card : ℕ) : ℝ) ≤
        Real.sqrt (L.length : ℝ) * N := by
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin L.length))
        (fun _ => (1 : ℝ))
        (fun i => Real.sqrt (((L.get i).1.card * (L.get i).2.1.card : ℕ) : ℝ))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h1
      have hsq : ∑ i : Fin L.length,
          Real.sqrt (((L.get i).1.card * (L.get i).2.1.card : ℕ) : ℝ) ^ 2 = N ^ 2 := by
        have hs : ∑ i : Fin L.length,
            Real.sqrt (((L.get i).1.card * (L.get i).2.1.card : ℕ) : ℝ) ^ 2 =
            (L.map (fun r => (((r.1.card * r.2.1.card : ℕ) : ℝ)))).sum := by
          rw [hlist_sum L (fun r => ((r.1.card * r.2.1.card : ℕ) : ℝ))]
          exact Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (Nat.cast_nonneg _))
        rw [hs, show (L.map (fun r => ((r.1.card * r.2.1.card : ℕ) : ℝ))).sum =
            (((L.map (fun r => r.1.card * r.2.1.card)).sum : ℕ) : ℝ) by
          rw [Nat.cast_list_sum, List.map_map]; rfl, hsum, Finset.card_univ]
        push_cast [N]; ring
      rw [hsq, Real.sqrt_sq (le_of_lt hNpos)] at h1
      exact h1
    have htot_le : (((Finset.univ.filter good).card : ℝ)) ≤
        q ^ (k - 1) * N / (n : ℝ) +
        11 * (k : ℝ) * ρ ^ k * Real.sqrt ((2 : ℝ) ^ T.depth) * N := by
      have hmap_eq : (L.map (Nat.cast ∘ fun q : Finset V × Finset V × (V → V) × (V → V) =>
          ((q.1 ×ˢ q.2.1).filter good).card)).sum =
          ∑ i : Fin L.length, ((((L.get i).1 ×ˢ (L.get i).2.1).filter good).card : ℝ) :=
        hlist_sum L (fun r => (((r.1 ×ˢ r.2.1).filter good).card : ℝ))
      rw [huniv, hpart good, Nat.cast_list_sum, List.map_map, hmap_eq]
      have h1 : ∑ i : Fin L.length,
            ((((L.get i).1 ×ˢ (L.get i).2.1).filter good).card : ℝ) ≤
          q ^ (k - 1) / ((n : ℝ) * N) *
            (∑ i : Fin L.length, (((L.get i).1.card * (L.get i).2.1.card : ℕ) : ℝ)) +
          11 * (k : ℝ) * ρ ^ k *
            (∑ i : Fin L.length,
              Real.sqrt (((L.get i).1.card * (L.get i).2.1.card : ℕ) : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun i _ => hleaf_le (L.get i) (List.get_mem L i))
      have hsum' : ∑ i : Fin L.length, (((L.get i).1.card * (L.get i).2.1.card : ℕ) : ℝ) =
          N ^ 2 := by
        rw [← hlist_sum L (fun r => ((r.1.card * r.2.1.card : ℕ) : ℝ)),
          show (L.map (fun r => ((r.1.card * r.2.1.card : ℕ) : ℝ))).sum =
            (((L.map (fun r => r.1.card * r.2.1.card)).sum : ℕ) : ℝ) by
          rw [Nat.cast_list_sum, List.map_map]; rfl, hsum, Finset.card_univ]
        push_cast [N]; ring
      rw [hsum'] at h1
      have hterm1 : q ^ (k - 1) / ((n : ℝ) * N) * N ^ 2 = q ^ (k - 1) * N / (n : ℝ) := by
        field_simp
      rw [hterm1] at h1
      have hlen' : Real.sqrt (L.length : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ T.depth) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hlen)
      have hterm2 : 11 * (k : ℝ) * ρ ^ k *
            (∑ i : Fin L.length,
              Real.sqrt (((L.get i).1.card * (L.get i).2.1.card : ℕ) : ℝ)) ≤
          11 * (k : ℝ) * ρ ^ k * Real.sqrt ((2 : ℝ) ^ T.depth) * N := by
        have hc0 : 0 ≤ 11 * (k : ℝ) * ρ ^ k :=
          mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k))
            (pow_nonneg (le_of_lt hρpos) k)
        calc 11 * (k : ℝ) * ρ ^ k * _
            ≤ 11 * (k : ℝ) * ρ ^ k * (Real.sqrt (L.length : ℝ) * N) :=
              mul_le_mul_of_nonneg_left hcs hc0
          _ ≤ 11 * (k : ℝ) * ρ ^ k * (Real.sqrt ((2 : ℝ) ^ T.depth) * N) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen' (le_of_lt hNpos)) hc0
          _ = 11 * (k : ℝ) * ρ ^ k * Real.sqrt ((2 : ℝ) ^ T.depth) * N := by ring
      linarith
    refine le_trans htot_le ?_
    rw [htot_eq, add_mul]
    have he1 : 1 / (n : ℝ) ^ 2 * ((n : ℝ) * q ^ (k - 1) * N) = q ^ (k - 1) * N / (n : ℝ) := by
      field_simp
    rw [he1]
    have he2 : ρ ^ k ≤ (ρ / q) ^ k * ((n : ℝ) * q ^ (k - 1)) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hqpos k), ← hqk_eq]
      have hqn : q ≤ (n : ℝ) := by simp only [q]; linarith
      calc ρ ^ k * (q * q ^ (k - 1)) = q * (ρ ^ k * q ^ (k - 1)) := by ring
        _ ≤ (n : ℝ) * (ρ ^ k * q ^ (k - 1)) :=
            mul_le_mul_of_nonneg_right hqn
              (mul_nonneg (pow_nonneg (le_of_lt hρpos) k) (pow_nonneg (le_of_lt hqpos) _))
        _ = ρ ^ k * ((n : ℝ) * q ^ (k - 1)) := by ring
    have hle2 : 11 * (k : ℝ) * ρ ^ k * Real.sqrt ((2 : ℝ) ^ T.depth) * N ≤
        11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ T.depth) * (ρ / q) ^ k *
          ((n : ℝ) * q ^ (k - 1) * N) := by
      have hc0 : 0 ≤ 11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ T.depth) * N :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k))
          (Real.sqrt_nonneg _)) (le_of_lt hNpos)
      calc 11 * (k : ℝ) * ρ ^ k * Real.sqrt ((2 : ℝ) ^ T.depth) * N
          = (11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ T.depth) * N) * ρ ^ k := by ring
        _ ≤ (11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ T.depth) * N) *
              ((ρ / q) ^ k * ((n : ℝ) * q ^ (k - 1))) :=
            mul_le_mul_of_nonneg_left he2 hc0
        _ = 11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ T.depth) * (ρ / q) ^ k *
              ((n : ℝ) * q ^ (k - 1) * N) := by ring
    linarith
  refine ⟨hdist, ?_, ?_⟩
  · intro C ε Ω _ _ R hgap ⟨hdep, hsucc⟩
    set D := Finset.univ.filter (fun p : V × V => G.dist p.1 p.2 = k)
    have hDcard : (D.card : ℝ) = (distPairsCard G k Finset.univ Finset.univ : ℝ) := by
      have he : D = (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => G.dist p.1 p.2 = k) := by
        ext p; simp [D]
      rw [he]; rfl
    have hdouble : ∑ p ∈ D, ((Finset.univ.filter (fun ω : Ω =>
          IsValidDistOutput G k p.1 p.2 ((R ω).eval p.1 p.2).1 ((R ω).eval p.1 p.2).2)).card : ℝ) =
        ∑ ω : Ω, ((Finset.univ.filter (fun p : V × V =>
          G.dist p.1 p.2 = k ∧
            IsValidDistOutput G k p.1 p.2 ((R ω).eval p.1 p.2).1
              ((R ω).eval p.1 p.2).2)).card : ℝ) := by
      have hL : ∀ p : V × V, ((Finset.univ.filter (fun ω : Ω =>
          IsValidDistOutput G k p.1 p.2 ((R ω).eval p.1 p.2).1
            ((R ω).eval p.1 p.2).2)).card : ℝ) =
          ∑ ω : Ω, if IsValidDistOutput G k p.1 p.2 ((R ω).eval p.1 p.2).1
            ((R ω).eval p.1 p.2).2 then (1 : ℝ) else 0 := by
        intro p; simp [Finset.sum_boole]
      have hR : ∀ ω : Ω, ((Finset.univ.filter (fun p : V × V =>
          G.dist p.1 p.2 = k ∧ IsValidDistOutput G k p.1 p.2 ((R ω).eval p.1 p.2).1
            ((R ω).eval p.1 p.2).2)).card : ℝ) =
          ∑ p : V × V, if G.dist p.1 p.2 = k ∧
            IsValidDistOutput G k p.1 p.2 ((R ω).eval p.1 p.2).1
              ((R ω).eval p.1 p.2).2 then (1 : ℝ) else 0 := by
        intro ω; simp [Finset.sum_boole]
      simp_rw [hL, hR]
      rw [Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl (fun p _ => ?_)) Finset.sum_comm
      by_cases h1 : G.dist p.1 p.2 = k <;> simp [h1]
    have hlow : (1 - ε) * (Fintype.card Ω : ℝ) * (D.card : ℝ) ≤
        ∑ p ∈ D, ((Finset.univ.filter (fun ω : Ω =>
          IsValidDistOutput G k p.1 p.2 ((R ω).eval p.1 p.2).1
            ((R ω).eval p.1 p.2).2)).card : ℝ) := by
      have : (1 - ε) * (Fintype.card Ω : ℝ) * (D.card : ℝ) =
          ∑ _p ∈ D, (1 - ε) * (Fintype.card Ω : ℝ) := by simp [mul_comm]
      rw [this]
      exact Finset.sum_le_sum (fun p hp => hsucc p.1 p.2 (Finset.mem_filter.mp hp).2)
    have hup : ∑ ω : Ω, ((Finset.univ.filter (fun p : V × V =>
          G.dist p.1 p.2 = k ∧
            IsValidDistOutput G k p.1 p.2 ((R ω).eval p.1 p.2).1
              ((R ω).eval p.1 p.2).2)).card : ℝ) ≤
        (Fintype.card Ω : ℝ) *
          ((1 / (n : ℝ) ^ 2 + 11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ C) * (ρ / q) ^ k) *
            (D.card : ℝ)) := by
      have : (Fintype.card Ω : ℝ) *
          ((1 / (n : ℝ) ^ 2 + 11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ C) * (ρ / q) ^ k) *
            (D.card : ℝ)) =
          ∑ _ω : Ω, (1 / (n : ℝ) ^ 2 + 11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ C) * (ρ / q) ^ k) *
            (D.card : ℝ) := by simp
      rw [this]
      refine Finset.sum_le_sum (fun ω _ => ?_)
      rw [hDcard]
      refine le_trans (hdist (R ω)) (mul_le_mul_of_nonneg_right ?_ (le_of_lt htot_pos))
      have hpow : (2 : ℝ) ^ (R ω).depth ≤ (2 : ℝ) ^ C :=
        pow_le_pow_right₀ (by norm_num) (hdep ω)
      have : 11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ (R ω).depth) * (ρ / q) ^ k ≤
          11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ C) * (ρ / q) ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpow)
            (mul_nonneg (by norm_num) (Nat.cast_nonneg k)))
          (pow_nonneg (div_nonneg (le_of_lt hρpos) (le_of_lt hqpos)) k)
      linarith
    rw [hdouble] at hlow
    have hΩD : 0 < (Fintype.card Ω : ℝ) * (D.card : ℝ) :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by rwa [hDcard])
    have hineq : 1 - ε ≤
        1 / (n : ℝ) ^ 2 + 11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ C) * (ρ / q) ^ k := by
      have : (1 - ε) * ((Fintype.card Ω : ℝ) * (D.card : ℝ)) ≤
          (1 / (n : ℝ) ^ 2 + 11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ C) * (ρ / q) ^ k) *
            ((Fintype.card Ω : ℝ) * (D.card : ℝ)) := by linarith
      exact le_of_mul_le_mul_right this hΩD
    have hkpos : 0 < 11 * (k : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
    have hrt : (1 - ε - 1 / (n : ℝ) ^ 2) / (11 * (k : ℝ)) * (q / ρ) ^ k ≤
        Real.sqrt ((2 : ℝ) ^ C) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hkpos]
      have h1 : 1 - ε - 1 / (n : ℝ) ^ 2 ≤
          11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ C) * (ρ / q) ^ k := by linarith
      have hmul : (ρ / q) ^ k * (q / ρ) ^ k = 1 := by
        rw [← mul_pow, div_mul_div_cancel₀ (ne_of_gt hqpos), div_self (ne_of_gt hρpos), one_pow]
      calc (1 - ε - 1 / (n : ℝ) ^ 2) * (q / ρ) ^ k
          ≤ (11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ C) * (ρ / q) ^ k) * (q / ρ) ^ k :=
            mul_le_mul_of_nonneg_right h1
              (pow_nonneg (div_nonneg (le_of_lt hqpos) (le_of_lt hρpos)) k)
        _ = Real.sqrt ((2 : ℝ) ^ C) * (11 * (k : ℝ)) := by
            rw [mul_assoc (11 * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ C)), hmul]; ring
    have hnn : 0 ≤ (1 - ε - 1 / (n : ℝ) ^ 2) / (11 * (k : ℝ)) * (q / ρ) ^ k :=
      mul_nonneg (div_nonneg (le_of_lt hgap) (le_of_lt hkpos))
        (pow_nonneg (div_nonneg (le_of_lt hqpos) (le_of_lt hρpos)) k)
    have hsq := pow_le_pow_left₀ hnn hrt 2
    rw [Real.sq_sqrt (pow_nonneg (by norm_num) C), mul_pow, ← pow_mul, mul_comm k 2] at hsq
    exact hsq
  · intro R ⟨A, B, hterm, hcov⟩
    have htwo := (terminal_rectangle_area_bounds G n k Λ hn hk hreg hgirth hΛ hspec).1
    have hcover : (distPairsCard G k Finset.univ Finset.univ : ℝ) ≤
        ∑ i : Fin R, (distPairsCard G k (A i) (B i) : ℝ) := by
      rw [← Nat.cast_sum]; apply Nat.cast_le.mpr
      unfold distPairsCard
      calc ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => G.dist p.1 p.2 = k)).card
          ≤ (Finset.univ.biUnion (fun i : Fin R =>
              ((A i ×ˢ B i).filter (fun p : V × V => G.dist p.1 p.2 = k)))).card := by
            refine Finset.card_le_card (fun p hp => ?_)
            have hd := (Finset.mem_filter.mp hp).2
            obtain ⟨i, hiA, hiB⟩ := hcov p.1 p.2 hd
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiA, hiB⟩, hd⟩⟩
        _ ≤ ∑ i : Fin R, ((A i ×ˢ B i).filter (fun p : V × V => G.dist p.1 p.2 = k)).card :=
            Finset.card_biUnion_le
    have hRpos : 0 < R := by
      rcases eq_or_ne R 0 with rfl | h
      · have hz : (∑ i : Fin 0, (distPairsCard G k (A i) (B i) : ℝ)) = 0 := by simp
        linarith
      · omega
    have hbound : ∀ i : Fin R, (distPairsCard G k (A i) (B i) : ℝ) <
        225 * (k : ℝ) ^ 2 * (ρ ^ (2 * k) / q ^ k) * N := by
      intro i
      have hpos_rhs : 0 < 225 * (k : ℝ) ^ 2 * (ρ ^ (2 * k) / q ^ k) * N :=
        mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))))
          (div_pos (pow_pos hρpos _) (pow_pos hqpos _))) hNpos
      by_cases hne : (A i).Nonempty ∧ (B i).Nonempty
      · have harea := htwo (A i) (B i) hne.1 hne.2 (hterm i)
        have hsqrt : Real.sqrt (((A i).card : ℝ) * ((B i).card : ℝ)) <
            15 * (k : ℝ) * (ρ / q) ^ k * N := by
          have hrhs : 0 ≤ 15 * (k : ℝ) * (ρ / q) ^ k * N :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k))
              (pow_nonneg (div_nonneg (le_of_lt hρpos) (le_of_lt hqpos)) k)) (le_of_lt hNpos)
          rw [← Real.sqrt_sq hrhs]
          refine Real.sqrt_lt_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
          convert harea using 1
          rw [mul_comm 2 k, pow_mul]; ring
        have hup := p12_terminal_dist_le_hashimoto G n k Λ hn hk hreg hgirth hΛ hspec
          (A i) (B i) (hterm i)
        have ht1 : q ^ (k - 1) * ((A i).card : ℝ) * ((B i).card : ℝ) / ((n : ℝ) * N) <
            60 * (k : ℝ) ^ 2 * (ρ ^ (2 * k) / q ^ k) * N := by
          have h1 : q ^ (k - 1) * ((A i).card : ℝ) * ((B i).card : ℝ) / ((n : ℝ) * N) <
              q ^ (k - 1) * (225 * (k : ℝ) ^ 2 * (ρ / q) ^ (2 * k) * N ^ 2) / ((n : ℝ) * N) := by
            rw [mul_assoc (q ^ (k - 1))]
            exact div_lt_div_of_pos_right
              (mul_lt_mul_of_pos_left harea (pow_pos hqpos _)) (mul_pos hnpos hNpos)
          have h2 : q ^ (k - 1) * (225 * (k : ℝ) ^ 2 * (ρ / q) ^ (2 * k) * N ^ 2) /
                ((n : ℝ) * N) =
              (225 / ((n : ℝ) * q)) * (k : ℝ) ^ 2 * (ρ ^ (2 * k) / q ^ k) * N := by
            rw [div_pow, show 2 * k = k + k by ring, pow_add q k k, ← hqk_eq]
            field_simp
          rw [h2] at h1
          have hnq6 : (225 : ℝ) / ((n : ℝ) * q) ≤ 60 := by
            rw [div_le_iff₀ (mul_pos hnpos hqpos)]; nlinarith
          have h3 : (225 / ((n : ℝ) * q)) * (k : ℝ) ^ 2 * (ρ ^ (2 * k) / q ^ k) * N ≤
              60 * (k : ℝ) ^ 2 * (ρ ^ (2 * k) / q ^ k) * N :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hnq6 (sq_nonneg _))
                (div_nonneg (pow_nonneg (le_of_lt hρpos) _) (pow_nonneg (le_of_lt hqpos) _)))
              (le_of_lt hNpos)
          linarith
        have ht2 : 11 * (k : ℝ) * ρ ^ k * Real.sqrt (((A i).card : ℝ) * ((B i).card : ℝ)) <
            165 * (k : ℝ) ^ 2 * (ρ ^ (2 * k) / q ^ k) * N := by
          have hc : 0 < 11 * (k : ℝ) * ρ ^ k :=
            mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))) (pow_pos hρpos k)
          calc 11 * (k : ℝ) * ρ ^ k * Real.sqrt (((A i).card : ℝ) * ((B i).card : ℝ))
              < 11 * (k : ℝ) * ρ ^ k * (15 * (k : ℝ) * (ρ / q) ^ k * N) :=
                mul_lt_mul_of_pos_left hsqrt hc
            _ = 165 * (k : ℝ) ^ 2 * (ρ ^ (2 * k) / q ^ k) * N := by
                rw [div_pow, show 2 * k = k + k by ring, pow_add ρ k k]; ring
        linarith
      · have h0 : distPairsCard G k (A i) (B i) = 0 := by
          unfold distPairsCard
          rcases not_and_or.mp hne with hA | hB
          · simp [Finset.not_nonempty_iff_eq_empty.mp hA]
          · simp [Finset.not_nonempty_iff_eq_empty.mp hB]
        rw [h0, Nat.cast_zero]; exact hpos_rhs
    have hneR : Nonempty (Fin R) := ⟨⟨0, hRpos⟩⟩
    have hsum_lt : ∑ i : Fin R, (distPairsCard G k (A i) (B i) : ℝ) <
        (R : ℝ) * (225 * (k : ℝ) ^ 2 * (ρ ^ (2 * k) / q ^ k) * N) := by
      calc ∑ i : Fin R, (distPairsCard G k (A i) (B i) : ℝ)
          < ∑ _i : Fin R, 225 * (k : ℝ) ^ 2 * (ρ ^ (2 * k) / q ^ k) * N :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hbound i)
        _ = (R : ℝ) * (225 * (k : ℝ) ^ 2 * (ρ ^ (2 * k) / q ^ k) * N) := by simp
    have hqN : q ^ k * N < (distPairsCard G k Finset.univ Finset.univ : ℝ) := by
      rw [htot_eq, ← hqk_eq]
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right (by simp only [q]; linarith) (pow_pos hqpos _)) hNpos
    have hfin : q ^ k * N < 225 * (k : ℝ) ^ 2 * (R : ℝ) * (ρ ^ (2 * k) / q ^ k) * N := by
      linarith
    have hfin' : q ^ k < 225 * (k : ℝ) ^ 2 * (R : ℝ) * (ρ ^ (2 * k) / q ^ k) :=
      lt_of_mul_lt_mul_right hfin (le_of_lt hNpos)
    rw [div_pow, div_lt_iff₀ (pow_pos hρpos _)]
    have hqkp : 0 < q ^ k := pow_pos hqpos k
    have : q ^ (2 * k) = q ^ k * q ^ k := by rw [show 2 * k = k + k by ring, pow_add]
    rw [this]
    have := mul_lt_mul_of_pos_right hfin' hqkp
    rw [show 225 * (k : ℝ) ^ 2 * (R : ℝ) * (ρ ^ (2 * k) / q ^ k) * q ^ k =
      225 * (k : ℝ) ^ 2 * (R : ℝ) * ρ ^ (2 * k) by field_simp] at this
    exact this

section
open Finset Matrix Polynomial Equiv SimpleGraph Function Real
private lemma p3_m {a : Type*} [Fintype a] {p : a →
 Prop} [DecidablePred p] {x : a} (h : p x) : x ∈ univ.filter p:=mem_filter.2 ⟨mem_univ x,h⟩
private lemma p3_F {a : Type*} {p : a →
 Prop} [DecidablePred p] {s : Finset a} {x : a} : x ∈ s.filter p ↔ x ∈ s ∧ p x:=mem_filter
private lemma p3_R {a b c : ℝ} (h : a ≤ b) (p : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h p
private lemma p3_C (n : ℕ) : (0 : ℝ) ≤ n:=Nat.cast_nonneg n
private lemma p3_O {a b : ℕ} (h : a < b) : a % b = a:=Nat.mod_eq_of_lt h
private lemma p3_W {a b : ℕ} (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n:=Nat.pow_le_pow_left h n
private lemma p3_G {a b : ℝ} (p : 0 ≤ a) (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n :=
  pow_le_pow_left₀ p h n
private lemma p3_Q {a : Type*} {s t : Finset a} (h : s ⊆ t) : s.card ≤ t.card:=card_le_card h
private def p3_e {r : ℕ} (p : Bool × Fin r) : Bool × Fin r:=(!p.1,p.2)
private lemma p3_n {r : ℕ} (p : Bool × Fin r) : p3_e (p3_e p) = p:=by cases p;simp[p3_e]
private lemma p3_v {r N : ℕ} (d : Fin r → Perm (Fin N)) (u : Fin N) (p : Bool × Fin r) :
 permStep d (permStep d u p) (p3_e p) = u:=by rcases p with⟨_|_,_⟩<;>simp[permStep,p3_e]
private lemma p3_E {r N : ℕ} (d : Fin r →
 Perm (Fin N)) (u v : Fin N) (p : Bool × Fin r) : permStep d u p = v ↔ permStep d v (p3_e p) = u :=
 ⟨fun h=>h▸p3_v d u p, fun h=>by simpa[h,p3_n]using p3_v d v (p3_e p)⟩
private lemma p3_V {k1 a x y : ℕ} (j : x < k1) (d : y < k1)
 (h : (a + x) % k1 = (a + y) % k1) : x = y := by
 have f {u v} (le:u≤v) (hv:v<k1) (e:(a+u) % k1=(a+v) % k1):u=v:=by
  have m:=(Nat.modEq_iff_dvd' (Nat.add_le_add_left le a)).1 e;rw[show a+v-(a+u)=v-u by omega]at m
  have:=Nat.eq_zero_of_dvd_of_lt m (by omega);omega
 exact(le_total x y).elim (fun g=>f g d h) fun g=>(f g j h.symm).symm
private def p3_a {L : ℕ} (i : Fin L) : Fin L:=⟨(i.1+1) % L,Nat.mod_lt _ (Nat.pos_of_ne_zero (by
 have:=i.2;omega))⟩
private def p3_c {k1 : ℕ} (i : Fin k1) (t : ℕ) : Fin k1:=⟨(i.1+t) % k1,Nat.mod_lt _ (by
 have:=i.2;omega)⟩
private lemma p3_l {k1 : ℕ} (i : Fin k1) : p3_c i 0 = i:=Fin.ext (p3_O i.2)
private lemma p3_B {k1 : ℕ} (i : Fin k1) (t : ℕ) : p3_c i (t + 1) = p3_a (p3_c i t) :=
  Fin.ext (by simp[p3_c,p3_a,add_assoc])
private lemma p3_L {k1 : ℕ} (i : Fin k1) {x y : ℕ} (h : x < k1) (d : y < k1) (e : p3_c i x =
 p3_c i y) : x = y:=p3_V h d (congrArg Fin.val e)
private lemma p3_Z {k1 : ℕ} {h j : Fin k1} (o : h ≠ j) : ∃ d, 1 ≤ d ∧ d < k1 ∧ p3_c (p3_a h) (d -
 1) = j ∧
  ∀ t < d - 1, p3_c (p3_a h) t ≠ h ∧ p3_c (p3_a h) t ≠ j := by
 have:=Fin.val_ne_of_ne o; let d := if h.1<j.1 then j.1-h.1 else j.1+k1-h.1
 have p:1≤d∧d<k1:=by dsimp only[d];split_ifs<;>omega
 have q:p3_c (p3_a h) (d-1)=j:=Fin.ext (by
  dsimp only[p3_c,p3_a];rw[Nat.mod_add_mod, show h.1+1 + (d-1)=h.1+d by
   omega];dsimp only[d];split_ifs
  · rw[Nat.add_sub_of_le (by omega),p3_O j.2]
  · rw[show h.1+(j.1+k1-h.1)=j.1+k1 by omega,Nat.add_mod_right,p3_O j.2])
 exact⟨d,p.1,p.2,q, fun t ht =>
  ⟨fun e=>by have:=p3_L h (by omega) (by omega) ((show p3_c h (t+1) =
    p3_c (p3_a h) t from Fin.ext (by simp[p3_c,p3_a,add_assoc,
                                      add_comm 1])).trans (e.trans (p3_l h).symm));omega,
   fun e=>by have:=p3_L _ (by omega) (by omega) (e.trans q.symm);omega⟩⟩
private lemma p3_P : ∀ k, k ≤ 2 ^ k
 | 0=>by simp
 | k+1=>by rw[pow_succ'];nlinarith [Nat.one_le_pow k 2 (by omega),p3_P k]
private def p3_o {N : ℕ} (e : Fin N → Finset (Fin N)) (S : Finset (Fin N)) : ℕ → Finset (Fin N)
 | 0=>S
 | d+1=>p3_o e S d∪(p3_o e S d).biUnion e
private lemma p3_S {N : ℕ} (d : Fin N → Finset (Fin N)) (S : Finset (Fin N))
 {a b : ℕ} (h : a ≤ b) : p3_o d S a ⊆ p3_o d S b := by
 induction b,h using Nat.le_induction with
 | base=>exact Subset.rfl
 | succ _ _ ih=>exact ih.trans subset_union_left
private lemma p3_X {N D : ℕ} {h : Fin N → Finset (Fin N)} (e : ∀ z, (h z).card ≤
 D) (S : Finset (Fin N)) : ∀ d, (p3_o h S d).card ≤ S.card * (D + 1) ^ d
 | 0=>by simp[p3_o]
 | d+1=>((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans
  (by simpa using sum_le_sum fun z _=>e z)) _)).trans (by rw[pow_succ];nlinarith [p3_X e S d])
private lemma p3_w {r L : ℕ} (w : Fin L → Bool × Fin r) : IsCyclicallyReducedWord w ↔ ∀ i,
 w (p3_a i) ≠ p3_e (w i):=⟨fun h i=>h i _ rfl, fun h i j e=>(Fin.ext e:j=p3_a i)▸h i⟩
private lemma p3_0 {a : Type*} [Fintype a] [DecidableEq a] (A : Matrix a a ℝ) (k : ℕ) :
 trace (A ^ (k + 1)) = ∑ f : Fin (k + 1) → a, ∏ i, A (f i) (f (p3_a i)) := by
 have e (m):∀x y,(A^(m+1)) x y=∑g:Fin (m+1)→a,(if g 0=x then 1 else 0)*(∏i:Fin m,A (g i.castSucc) (g
  i.succ))*A (g (Fin.last m)) y :=
    by
  induction m with
  | zero =>
   intro x y;simp only[zero_add,pow_one,univ_eq_empty,prod_empty,mul_one,Fin.last_zero,ite_mul,
    one_mul,zero_mul]
   exact((Fintype.sum_equiv (funUnique (Fin 1) a) _ (fun z => if z=x then A z y else 0) fun _ =>
     rfl).trans (by simp)).symm
  | succ m d =>
   intro x y;rw[pow_succ,Matrix.mul_apply];simp_rw[d,sum_mul]
   refine sum_comm.trans ((Fintype.sum_prod_type' _).symm.trans (Fintype.sum_equiv ((prodComm _
    _).trans (Fin.snocEquiv fun _:Fin (m+2)=>a)) _ _ fun _ => ?_))
   dsimp only[trans_apply,prodComm_apply,Fin.snocEquiv,coe_fn_mk,Prod.swap]
   simp only[Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last, show(0:Fin (m+2)) =(0:Fin (m+
    1)).castSucc from rfl, show(Fin.last m).succ=Fin.last (m+1)from rfl,mul_assoc]
   congr 2;exact prod_congr rfl fun i _=>by rw[←Fin.castSucc_succ,Fin.snoc_castSucc]
 simp_rw[trace,Matrix.diag,e k];rw[sum_comm];refine sum_congr rfl fun f _ => ?_
 simp[Fin.prod_univ_castSucc, show p3_a (Fin.last k)=0 from Fin.ext (by simp[p3_a]),
  show ∀i:Fin k,p3_a i.castSucc=i.succ from fun i=>Fin.ext (by simp[p3_a])]
open scoped Classical in
private lemma p3_1 (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) : (univ.filter fun w : Fin (2 * m) →
 Bool × Fin r => IsCyclicallyReducedWord w).card =
  (2 * r - 1) ^ (2 * m) + (2 * r - 1) := by
 let J:Matrix (Bool×Fin r) (Bool×Fin r) ℝ := Matrix.of fun _ _=>1
 let P:Matrix (Bool×Fin r) (Bool×Fin r) ℝ := Matrix.of fun a b => if b=p3_e a then 1 else 0
 have d:(2*r:ℝ)≠0:=by exact_mod_cast show 2*r≠0 by omega
 have e:P*J=J:=by ext;simp[P,J,Matrix.mul_apply]
 have p:J*P=J:=by ext a b;simp[J,P,Matrix.mul_apply,
  show ∀x,b=p3_e x↔x=p3_e b from fun _=>⟨fun h=>h▸(p3_n _).symm, fun h =>
    h▸(p3_n _).symm⟩]
 have u:J*J=(2*r:ℝ)•J:=by ext;simp[J,Matrix.mul_apply,two_mul]
 have j (L):(-P)^L*J=(-1:ℝ)^L•J ∧(J-P)^L=(((2*(r:ℝ)-1)^L-(-1)^L)/(2*r))•J+(-P)^L:=by
  induction L with
  | zero=>simp
  | succ L z =>
   rcases z with⟨v,B⟩
   refine⟨by rw[pow_succ',mul_assoc,v,Matrix.mul_smul,neg_mul,e,pow_succ'];ext;simp, ?_⟩
   rw[pow_succ,B,add_mul,mul_sub,smul_mul_assoc,smul_mul_assoc,u,p,mul_sub,v,smul_smul,←sub_smul,
    sub_eq_add_neg (_•J),←add_assoc,←add_smul,←mul_neg,←pow_succ]
   congr 2;field_simp [d];ring
 have q:(-P)^2=1:=by
  rw[sq,neg_mul_neg];ext a b;simp only[P,of_apply,Matrix.mul_apply,one_apply,ite_mul,one_mul,
   zero_mul,sum_ite_eq',mem_univ, ↓reduceIte,p3_n];simp[eq_comm]
 have E:=congrArg trace (j (2*m)).2
 have o:trace ((J-P)^(2*m)) =
  (univ.filter fun w:Fin (2*m)→Bool×Fin r=>IsCyclicallyReducedWord w).card:=by
  rw[show 2*m=2*m-1+1 by omega,p3_0,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw:IsCyclicallyReducedWord w
  · simp[hw,J,P,(p3_w w).1 hw]
  · rcases not_forall.1 ((p3_w w).not.1 hw)with⟨i,A⟩
    rw[if_neg hw];exact(prod_eq_zero (mem_univ i) (by simp[J,P,not_not.1 A])).trans (by simp)
 rw[o,pow_mul (-P),q,one_pow,trace_add,trace_smul,Even.neg_one_pow ⟨m, by omega⟩,
  show trace J=2*r by simp[trace,Matrix.diag,J,two_mul],
  show trace (1:Matrix (Bool×Fin r) _ ℝ)=2*r by simp[trace,Matrix.diag,two_mul],
  smul_eq_mul,div_mul_cancel₀ _ d]at E
 exact Nat.cast_injective (R:=ℝ) (by push_cast [Nat.cast_sub (show 1≤2*r by omega)];linarith)
private def p3_b {r N L : ℕ} (d : Fin r → Perm (Fin N)) (e : Fin N) (w : Fin L → Bool × Fin r) : ℕ →
 Fin N
 | 0=>e
 | t+1 => if h:t<L then permStep d (p3_b d e w t) (w ⟨t,h⟩)else p3_b d e w t
open scoped Classical in
private lemma p3_a5 {r N L : ℕ} (hL : 1 ≤ L) (d : Fin r →
 Perm (Fin N)) : trace (permHashimotoMatrix d ^ L) = ∑ w ∈ univ.filter (fun w : Fin L →
  Bool × Fin r => IsCyclicallyReducedWord w),
   ∑ e : Fin N, if p3_b d e w L = e then (1 : ℝ) else 0 := by
 obtain⟨k,rfl⟩ : ∃k,L=k+1:=⟨L-1, by omega⟩
 rw[p3_0, show(∑f:Fin (k+1)→_,∏i,permHashimotoMatrix d (f i) (f (p3_a i))) =∑p:(Fin (k+1)→_)×(Fin
  (k+1)→_),∏i,permHashimotoMatrix d (p.2 i,p.1 i) (p.2 (p3_a i),p.1 (p3_a i))from Fintype.sum_equiv
  ((arrowProdEquivProdArrow ..).trans (prodComm ..)) _ _ fun
      _=>rfl,Fintype.sum_prod_type,sum_filter]
 refine sum_congr rfl fun w _ => ?_
 by_cases hw:IsCyclicallyReducedWord w;swap
 · rcases not_forall.1 ((p3_w w).not.1 hw)with⟨i,q⟩
   rw[if_neg hw];exact sum_eq_zero fun _ _ =>
     prod_eq_zero (mem_univ i) (by simp[permHashimotoMatrix, show w (p3_a i)=(!(w i).1,
                                    (w i).2)from not_not.1 q])
 rw[if_pos hw,←sum_fiberwise_of_maps_to (g := fun v:Fin (k+1)→Fin N=>v 0) fun _ _ =>
   mem_univ _]
 refine sum_congr rfl fun e _ => ?_
 have o {v:Fin (k+1)→Fin N} (z:v 0=e):(∀i,permStep d (v i) (w i)=v (p3_a i)) ↔
  (∀i:Fin (k+1),v i=p3_b d e w i.1)∧p3_b d e w (k+1)=e:=by
  refine⟨fun j => ?_, fun⟨he,hc⟩ i => ?_⟩
  · have q:∀t≤k+1,p3_b d e w t=v ⟨t % (k+1),Nat.mod_lt _ (by omega)⟩ := fun t=>by
     induction t with
     | zero=>exact fun _=>z.symm
     | succ t A =>
      intro ht; have B:=j ⟨t, by omega⟩
      rw[p3_b,dif_pos (by omega),A (by omega), show(⟨t % (k+1),_⟩:Fin (k+1))=⟨t, by
       omega⟩from Fin.ext (p3_O (by omega)),B];rfl
    exact⟨fun i=>by simpa[p3_O i.2]using(q i.1 i.2.le).symm, by simpa[z]using q (k+1) le_rfl⟩
  · simp only[he];by_cases h:i.1+1<k+1
    · simp[p3_a,p3_O h,p3_b,i.2]
    · rw[← show p3_b d e w (i.1+1)=_ from dif_pos i.2, show i.1+1=k+1 by omega,hc,
       show(p3_a i).1=0 by simp[p3_a, show i.1+1=k+1 by omega],p3_b]
 have E (v:Fin (k+1)→Fin N):(∏i,permHashimotoMatrix d (v i,w i) (v (p3_a i),w (p3_a i))) =
  if ∀i,permStep d (v i) (w i)=v (p3_a i) then 1 else 0:=by
  by_cases j:∀i,permStep d (v i) (w i)=v (p3_a i)
  · have G:∀i,w (p3_a i)≠(!(w i).1,(w i).2):=(p3_w w).1 hw;simp[j,permHashimotoMatrix,G]
  · rcases not_forall.1 j with⟨i,
     q⟩;rw[if_neg j];exact prod_eq_zero (mem_univ i) (by simp[permHashimotoMatrix,q])
 simp_rw[E];by_cases hc:p3_b d e w (k+1)=e
 · rw[if_pos hc,sum_eq_single (fun i:Fin (k+1)=>p3_b d e w i.1) (fun v u ne =>
     if_neg fun j=>ne (funext ((o (p3_F.1 u).2).1 j).1)) fun h=>(h (p3_m rfl)).elim,if_pos ((o
      rfl).2 ⟨fun _=>rfl,hc⟩)]
 · rw[if_neg hc];exact sum_eq_zero fun v u=>if_neg fun j=>hc ((o (p3_F.1 u).2).1 j).2
open scoped Classical in
private lemma p3_2 {N : ℕ} (S : Finset (Fin N × Fin N)) (a b : Fin N) (w : ∀ p ∈ S,
 p.1 ≠ a) (u : ∀ p ∈ S, p.2 ≠ b) (E : ∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p.1 = q.1) : (N - S.card) *
  (univ.filter fun d : Perm (Fin N) => ∀ p ∈ insert (a, b) S, d p.1 = p.2).card =
  (univ.filter fun d : Perm (Fin N) => ∀ p ∈ S, d p.1 = p.2).card := by
 symm;rw[card_eq_sum_card_fiberwise (t:=univ\S.image Prod.snd) (f := fun d=>d a) fun d hσ =>
  mem_sdiff.2 ⟨mem_univ _, fun h=>by
   rcases mem_image.1 h with⟨p,j,e⟩;exact w p j (d.injective (((p3_F.1 hσ).2 p j).trans e))⟩,
  sum_congr rfl (g := fun _=>(univ.filter fun d:Perm (Fin N)=>∀p∈insert (a,b) S,d p.1 =p.2).card)
   fun c B => ?_,sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),
  card_image_of_injOn fun p j q z e=>Prod.ext (E p j q z e) e,card_univ,Fintype.card_fin]
 have o:∀p∈S,p.2≠c := fun p j e=>(mem_sdiff.1 B).2 (mem_image.2 ⟨p,j,e⟩)
 exact card_bij (fun d _=>swap b c*d) (fun d h=>by
  rcases p3_F.1 h with⟨v,A⟩
  exact p3_m (fun p j=>(mem_insert.1 j).elim (fun e=>by simp[e,A]) fun j=>by simp[(p3_F.1 v).2 p j,
   swap_apply_of_ne_of_ne (u p j) (o p j)]))
  (fun _ _ _ _=>mul_left_cancel) fun d h=>⟨swap b c*d,p3_F.2 ⟨p3_F.2 ⟨mem_univ _,fun p j=>by
    simp[(p3_F.1 h).2 p (mem_insert_of_mem j),swap_apply_of_ne_of_ne (u p j) (o p j)]⟩,
   by simp[(p3_F.1 h).2 _ (mem_insert_self _ _)]⟩, by ext;simp⟩
private def p3_p {r N : ℕ} (d : Fin r → Perm (Fin N)) (F : Fin r → Finset (Fin N × Fin N)) : Prop :=
  ∀j,∀p∈F j,d j p.1=p.2
open scoped Classical in
private noncomputable def p3_h {r N : ℕ} (F : Fin r → Finset (Fin N × Fin N)) : ℕ :=
  (univ.filter fun d:Fin r→Perm (Fin N)=>p3_p d F).card
open scoped Classical in
private lemma p3_a6 {r N K : ℕ} (F : Fin r → Finset (Fin N × Fin N)) (hK : K ≤ N) (I : ∀ j,
 (F j).card ≤ K) :
 (N - K) ^ (∑ j, (F j).card) * p3_h F ≤ Fintype.card (Fin r → Perm (Fin N)) := by
 have B:∀S:Finset (Fin N×Fin N),S.card≤K→((∀p∈S,∀q∈S,p.1=q.1 → p.2=q.2) ∧∀p∈S,∀q∈S,p.2=q.2 → p.1=
  q.1) →(N-K)^S.card*(univ.filter fun d:Perm (Fin N)=>∀p∈S,d p.1=p.2).card ≤
   N.factorial:=by
  intro S;induction S using Finset.induction_on with
  | empty=>intro _ _;simp[Fintype.card_perm]
  | @insert p S hp ih =>
   intro H A;rw[card_insert_of_notMem hp]at H ⊢;rw[pow_succ,mul_assoc]
   have E:(∀p∈S,∀q∈S,p.1=q.1 → p.2=q.2)∧∀p∈S,∀q∈S,p.2=q.2 → p.1=q.1 :=⟨fun a w b v=>A.1 a
    (mem_insert_of_mem w) b (mem_insert_of_mem v), fun a w b v =>
       A.2 a (mem_insert_of_mem w) b (mem_insert_of_mem v)⟩
   exact(Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by omega)).trans_eq (p3_2 S p.1 p.2 (fun q
    z e=>hp (Prod.ext e (A.1 q (mem_insert_of_mem z) p (mem_insert_self p S) e)▸z)) (fun q z e=> hp
    (Prod.ext (A.2 q (mem_insert_of_mem z) p (mem_insert_self p S) e) e▸z)) E.2))).trans
      (ih (by omega) E)
 rcases(univ.filter fun o=>p3_p o F).eq_empty_or_nonempty with he|⟨o,u⟩; · simp[p3_h,he]
 have J:∀G:Fin r→Finset (Fin N×Fin N),p3_h G=∏j,(univ.filter fun d:Perm (Fin N) =>
   ∀q∈G j,d q.1=q.2).card := fun G=>by
    rw[p3_h,←Fintype.card_piFinset];exact congrArg card (by ext;simp[p3_p,Fintype.mem_piFinset])
 rw[J,←prod_pow_eq_pow_sum,←prod_mul_distrib,Fintype.card_fun,Fintype.card_perm,
  Fintype.card_fin, show N.factorial^Fintype.card (Fin r)=∏_:Fin r,N.factorial by simp]
 exact prod_le_prod (fun _ _=>Nat.zero_le _) fun j _=>by
  have h:=(p3_F.1 u).2 j
  exact B _ (I j) ⟨fun _ w _ v e=>(h _ w).symm.trans (e▸h _ v), fun _ w _ v e =>
    (o j).injective ((h _ w).trans (e.trans (h _ v).symm))⟩
private def p3_s {r N : ℕ} (u : Fin N) (p : Bool × Fin r) (v : Fin N) : Fin N × Fin N :=
  if p.1 then(v,u)else(u,v)
private lemma p3_H {r N : ℕ} (d : Fin r → Perm (Fin N)) (u : Fin N) (p : Bool × Fin r)
 (v : Fin N) : permStep d u p = v ↔ d p.2 (p3_s u p v).1 = (p3_s u p v).2 := by
 rcases p with⟨_|_,_⟩; · simp[permStep,p3_s]
 simp only[permStep,p3_s, ↓reduceIte,symm_apply_eq];exact eq_comm
private def p3_x {r N : ℕ} (F : Fin r →
 Finset (Fin N × Fin N)) (u : Fin N) (p : Bool × Fin r) : Prop:=∃v,p3_s u p v∈F p.2
open scoped Classical in
private noncomputable def p3_f {r N : ℕ} (F : Fin r →
 Finset (Fin N × Fin N)) (u : Fin N) (p : Bool × Fin r) (v : Fin N) : Fin r →
  Finset (Fin N × Fin N):=update F p.2 (insert (p3_s u p v) (F p.2))
open scoped Classical in
private lemma p3_I {r N : ℕ} (d : Fin r → Perm (Fin N)) (F : Fin r →
 Finset (Fin N × Fin N)) (u : Fin N) (p : Bool × Fin r) (v : Fin N) :
 p3_p d (p3_f F u p v) ↔ p3_p d F ∧ permStep d u p = v := by
 refine⟨fun h=>⟨fun j q o=>h j q (by by_cases e:j=p.2;exacts[by simp[p3_f,←e,o], by
                                           simp[p3_f,e,o]]),
                                            (p3_H ..).2 (by simpa[p3_f]using h p.2 _ (by
                                                             simp[p3_f]))⟩, fun⟨h,s⟩ j q o => ?_⟩
 by_cases e:j=p.2;swap; · exact h j q (by simpa[p3_f,e]using o)
 subst e;exact(mem_insert.1 (by simpa[p3_f]using o)).elim (fun c=>by
  rw[c];exact(p3_H ..).1 s) (h p.2 q)
open scoped Classical in
private lemma p3_3 {r N : ℕ} (F : Fin r →
 Finset (Fin N × Fin N)) (u : Fin N) (p : Bool × Fin r) (v : Fin N) (z : ¬ p3_x F u p) :
 (N - (F p.2).card) * p3_h (p3_f F u p v) ≤ p3_h F := by
 rcases(univ.filter fun h=>p3_p h (p3_f F u p v)).eq_empty_or_nonempty with he|⟨h,o⟩
 · simp[p3_h,he]
 rcases(p3_I ..).1 (p3_F.1 o).2 with⟨A,B⟩; have E:=(p3_H ..).1 B;refine le_of_eq ?_
 have H:∀G:Fin r→Finset (Fin N×Fin N),p3_h G=∏j,(univ.filter fun d:Perm (Fin N) =>
   ∀q∈G j,d q.1=q.2).card := fun G=>by
    rw[p3_h,←Fintype.card_piFinset];exact congrArg card (by ext;simp[p3_p,Fintype.mem_piFinset])
 rw[H,H,←mul_prod_erase univ _ (mem_univ p.2),←mul_assoc, show p3_f F u p v p.2 =
  _ from update_self ..,
  p3_2 _ _ _ (fun q w e=>by
   have P:q.2=(p3_s u p v).2:=(A p.2 q w).symm.trans (e▸E)
   rcases p with⟨_|_,_⟩<;>exact z ⟨_,Prod.ext e P▸w⟩)
   (fun q w e=>by
    have O:=(h p.2).injective ((A p.2 q w).trans (e.trans E.symm))
    rcases p with⟨_|_,_⟩<;>exact z ⟨_,Prod.ext O e▸w⟩)
   (fun _ J _ I e=>(h p.2).injective ((A p.2 _ J).trans (e.trans (A p.2 _ I).symm))),
  prod_congr rfl (g := fun j=>(univ.filter fun d:Perm (Fin N)=>∀q∈F j,d q.1=q.2).card) fun j L=>by
   rw[p3_f,update_of_ne (ne_of_mem_erase L)],
  mul_prod_erase univ (fun j=>(univ.filter fun d:Perm (Fin N)=>∀q∈F j,d q.1 =q.2).card) (mem_univ
   p.2)]
open scoped Classical in
private lemma p3_4 {r N : ℕ} (F : Fin r → Finset (Fin N × Fin N)) (u : Fin N)
 (p : Bool × Fin r) (S : Finset (Fin N)) : ∑ v ∈ S, p3_h (p3_f F u p v) ≤ p3_h F := by
 dsimp only[p3_h];rw[←card_biUnion (t := fun v=>univ.filter fun d =>
   p3_p d (p3_f F u p v)) fun a _ b _ h=>disjoint_left.2 fun d a b =>
     h (((p3_I ..).1 (p3_F.1 a).2).2.symm.trans ((p3_I ..).1 (p3_F.1 b).2).2)]
 refine p3_Q fun d h => ?_;rcases mem_biUnion.1 h with⟨_,_,e⟩
 exact p3_m (((p3_I ..).1 (p3_F.1 e).2).1)
private def p3_d {r N : ℕ} (d : Fin r →
 Perm (Fin N)) (u : Fin N) (p : Bool × Fin r) : Fin r × Fin N:=(p.2,
  if p.1 then(d p.2).symm u else u)
open scoped Classical in
private lemma p3_a7 {r N s K : ℕ} (B : s ≤ K) (P : K ≤ N) (u z : Fin s → Fin N) (p : Fin s →
 Bool × Fin r) : (N - K) ^ s * (univ.filter fun d : Fin r → Perm (Fin N) => (∀ i,
  permStep d (u i) (p i) = z i) ∧ Injective fun i => p3_d d (u i) (p i)).card ≤
  Fintype.card (Fin r → Perm (Fin N)) := by
 rcases(univ.filter fun d:Fin r→Perm (Fin N)=>(∀i,permStep d (u i) (p i)=z i) ∧Injective fun i=>p3_d
  d (u i) (p i)).eq_empty_or_nonempty with he|⟨v,o⟩
 · simp[he]
 rcases(p3_F.1 o).2 with⟨B₀,A₀⟩
 let F:Fin r→Finset (Fin N×Fin N) := fun j=>(univ.filter fun i=>(p i).2 =j).image fun i=>p3_s (u i)
  (p i) (z i)
 have H (i):((p i).2,(p3_s (u i) (p i) (z i)).1)=p3_d v (u i) (p i):=by
  have h:=B₀ i;rcases e:p i with⟨_|_,_⟩<;>[rfl;exact Prod.ext rfl (e▸h).symm]
 have w:∑j,(F j).card=s:=by
  have O (j):(F j).card=(univ.filter fun i=>(p i).2=j).card :=
    card_image_of_injOn fun a I b J e=>A₀ (by
    have E:=H a;rw[(p3_F.1 I).2]at E; have G :=H b;rw[(p3_F.1 J).2]at G;exact E.symm.trans
     ((congrArg (fun x=>(j,x.1)) e).trans G))
  simp_rw[O,←card_eq_sum_card_fiberwise (f := fun i=>(p i).2) fun _ _=>mem_univ _,card_univ,
   Fintype.card_fin]
 refine(Nat.mul_le_mul_left _ (p3_Q (t:=univ.filter (p3_p · F)) fun d h=>p3_m (fun j q L=>by
  rcases mem_image.1 L with⟨i,A,rfl⟩
  rw[←(p3_F.1 A).2];exact(p3_H ..).1 ((p3_F.1 h).2.1 i)))).trans ?_
 rw[←w];exact p3_a6 F P fun j=>(single_le_sum (fun _ _ =>
   Nat.zero_le _) (mem_univ j)).trans (w▸B)
open scoped Classical in
private noncomputable def p3_i {r N L : ℕ} (d : Fin r → Perm (Fin N)) (e : Fin N) (w : Fin L →
 Bool × Fin r) : ℕ → Fin r → Finset (Fin N × Fin N)
 | 0 => fun _ => ∅
 | t+1 => if h:t<L then p3_f (p3_i d e w t) (p3_b d e w t) (w ⟨t,h⟩)
  (p3_b d e w (t+1))else p3_i d e w t
open scoped Classical in
private noncomputable def p3_y {r N L : ℕ} (d : Fin r → Perm (Fin N)) (e : Fin N) (w : Fin L →
 Bool × Fin r) (t : ℕ) : Finset (Fin N):=(range (t+1)).image (p3_b d e w)
open scoped Classical in
private lemma p3_J {r N L : ℕ} (d : Fin r → Perm (Fin N)) (e : Fin N) (w : Fin L →
 Bool × Fin r) : ∀ t, p3_p d (p3_i d e w t)
 | 0 => fun _ _ h=>(notMem_empty _ h).elim
 | t+1=>by dsimp only[p3_i];split_ifs with h <;>
  [exact(p3_I ..).2 ⟨p3_J d e w t, by simp[p3_b,h]⟩;exact p3_J d e w t]
open scoped Classical in
private lemma p3_5 {r N L : ℕ} (d : Fin r → Perm (Fin N)) (e : Fin N) (w : Fin L →
 Bool × Fin r) {t : ℕ} (ht : t ≤ L) (u : Fin N) (p : Bool × Fin r) : p3_x (p3_i d e w t) u p →
  ∃ (i : ℕ) (_ : i < t),
  (w ⟨i, by omega⟩ = p ∧ p3_b d e w i = u ∧ p3_b d e w (i + 1) = permStep d u p) ∨
  (p3_e (w ⟨i, by omega⟩) = p ∧ p3_b d e w (i + 1) = u ∧ p3_b d e w i = permStep d u p) := by
 rintro⟨v,j⟩;obtain rfl:v=permStep d u p:=((p3_H ..).2 (p3_J d e w t p.2 _ j)).symm
 induction t with
 | zero=>simp[p3_i]at j
 | succ k q =>
  have o:k<L:=by omega
  simp only[p3_i,dif_pos o,p3_f]at j;by_cases hj:p.2=(w ⟨k,o⟩).2;swap
  · rw[update_of_ne hj]at j;rcases q o.le j with⟨i,_,h⟩;exact⟨i, by omega,h⟩
  rw[←hj,update_self]at j;rcases mem_insert.1 j with z|j
  · refine⟨k,Nat.lt_succ_self k, ?_⟩
    rw[show p3_b d e w (k+1)=_ from dif_pos o]at z ⊢
    rcases p with⟨_|_,g7⟩<;>rcases hw:w ⟨k,o⟩with⟨_|_,g8⟩ <;> (rw[hw]at hj z;cases hj;simp_all
     [p3_s,p3_e,permStep])
  · rcases q o.le (hj▸j)with⟨i,hi,h⟩;exact⟨i, by omega,h⟩
open scoped Classical in
private noncomputable def p3_j {r N L : ℕ} (d : Fin r → Perm (Fin N)) (e : Fin N) (w : Fin L →
 Bool × Fin r) : Finset (Fin L):=univ.filter fun i =>
   ¬p3_x (p3_i d e w i.1) (p3_b d e w i.1) (w i)∧p3_b d e w (i.1+1)∈p3_y d e w i.1
open scoped Classical in
private lemma p3_6 {r N L : ℕ} {d : Fin r → Perm (Fin N)} {j : Fin N} {w : Fin L →
 Bool × Fin r} (z : IsCyclicallyReducedWord w) {f7 o : ℕ} (u₁ : o ≤ L) (B : p3_b d j w (f7 +
  1) ∉ p3_y d j w f7) (p : ∀ t (u : t < L), f7 < t → t < o → (⟨t, u⟩ : Fin L) ∉ p3_j d j w) :
 ∀ t, f7 ≤ t → t < o → p3_b d j w (t + 1) ∉ p3_y d j w t := by
 intro t q;induction t,q using Nat.le_induction with
 | base=>exact fun _=>B
 | succ t _ ih =>
  intro lt m; have v:t+1<L:=by omega
  refine p (t+1) v (by omega) lt (p3_m ⟨fun f => ?_,m⟩)
  rcases p3_5 d j w v.le _ _ f with⟨i,hi,⟨_,h,_⟩|⟨A,h,_⟩⟩
  · exact ih (by omega) (mem_image.2 ⟨i,mem_range.2 (by omega),h⟩)
  · exact if e:i=t then z ⟨i, by omega⟩ ⟨t+1, by
     omega⟩ (by simp[e,p3_O (by omega:t+1<L)]) A.symm else ih (by omega) (mem_image.2 ⟨i +
      1,mem_range.2 (by omega),h⟩)
open scoped Classical in
private lemma p3_7 {r N L : ℕ} {d : Fin r → Perm (Fin N)} {o : Fin N} {w : Fin L →
 Bool × Fin r} (B : IsCyclicallyReducedWord w) {j : ℕ} (q₁ : j ≤ L) (p : ∀ t (q : t < L), t < j →
  (⟨t, q⟩ : Fin L) ∉ p3_j d o w)
 {a b : ℕ} (A : a ≤ j) (z : b ≤ j) (v : p3_b d o w a = p3_b d o w b) : a = b := by
 have u {x y} (h:x<y) (hy:y≤j) (e:p3_b d o w x=p3_b d o w y):False:=p3_6 B q₁ (f7 :=
   0) (fun m=>p 0 (by omega) (by omega) (p3_m ⟨by simp[p3_x,p3_i],m⟩)) (fun t q _=>p t q)
   (y-1) (by omega) (by omega) (mem_image.2 ⟨x,mem_range.2 (by omega), by
    rwa[show y-1+1=y by omega]⟩)
 exact by_contra fun n=>(lt_or_gt_of_ne n).elim (fun h=>u h z v) fun h=>u h A v.symm
private def p3_u {r L : ℕ} (w : Fin L → Bool × Fin r) (p : ℕ) : Prop:=∃hp:1≤p∧p≤L,
 ∀i:Fin L,w i=w ⟨i.1 % p,(Nat.mod_lt _ hp.1).trans_le hp.2⟩
open scoped Classical in
private def p3_q {r N L : ℕ} (w : Fin L → Bool × Fin r) (d : Fin N) (p : ℕ) (e : Fin r →
 Perm (Fin N)) : Prop:=∃hp:1≤p∧p≤L,p3_u w p ∧
  ¬p3_x (p3_i e d w (p-1)) (p3_b e d w (p-1)) (w ⟨p-1, by omega⟩) ∧
  p3_b e d w p=d
open scoped Classical in
private lemma p3_a8 {r N L : ℕ} {q : Fin r → Perm (Fin N)} {o : Fin N} {w : Fin L →
 Bool × Fin r} (hw : IsCyclicallyReducedWord w) (Q : p3_b q o w L = o)
 (h1 : (p3_j q o w).card = 1) : ∃ p, 1 ≤ p ∧ p ∣ L ∧ p3_q w o p q := by
 rcases card_eq_one.1 h1 with⟨z,a4⟩; have E:=z.2
 rcases(p3_F.1 (a4▸mem_singleton_self z)).2 with⟨b0,b1⟩
 have a0 (t) (T:t<L) (n:t≠z.1):(⟨t,T⟩:Fin L)∉p3_j q o w := fun m =>
   n (congrArg Fin.val (mem_singleton.1 (a4▸m)))
 have H {a b} (ha:a≤z.1) (hb:b≤z.1):p3_b q o w a=p3_b q o w b→a=b :=
   p3_7 hw E.le (fun t T _=>a0 t T (by omega)) ha hb
 rcases mem_image.1 b1 with⟨s,a7,a6⟩; have hs:s≤z.1:=by have:=mem_range.1 a7;omega
 have O:=a6.symm; let J (j:ℕ) := if j=z.1 then s else j+1
 have B (j) (A:j≤z.1):J j≤z.1∧p3_b q o w (j+1)=p3_b q o w (J j):=by
  by_cases e:j=z.1; · simp[J,e,hs,O]
  simp[J,e];omega
 have Y {j c} (A:j≤z.1) (e:J j=c):(j=z.1∧c=s)∨(j<z.1∧c=j+1):=by
  subst e;by_cases h:j=z.1; · simp[J,h]
  simp[J,h];omega
 have a3 (t) (T:t<L) (lt:z.1<t):p3_x (p3_i q o w t) (p3_b q o w t) (w ⟨t,T⟩) :=
  by_contra fun nf=>p3_6 hw le_rfl (f7:=t) (fun m=>a0 t T (by omega) (p3_m ⟨nf,
   m⟩)) (fun u hu _ _=>a0 u hu (by omega))
   (L-1) (by omega) (by omega) (by
    rw[show L-1+1=L by omega,Q];exact mem_image.2 ⟨0, by simp,rfl⟩)
 have eF:∀t,z.1<t→t≤L → p3_i q o w t=p3_i q o w (z.1+1):=by
  intro t lt;induction t,lt using Nat.le_induction with
  | base=>exact fun _=>rfl
  | succ t lt ih =>
   intro h
   refine(dif_pos (by omega)).trans (by
    rcases a3 t (by omega) lt with⟨v,hv⟩
    rw[show p3_b q o w (t+1)=_ from dif_pos (by omega),(p3_H ..).2 (p3_J q o w t _ _ hv)]
    simpa[p3_f,insert_eq_of_mem hv]using ih (by omega))
 let G (u:ℕ):Option (Bool×Fin r) := if h:u<L then some (w ⟨u,h⟩)else none
 let W (u:ℕ):Option (Bool×Fin r):=(G u).map p3_e
 have S (t) (T:t<L) (lt:z.1<t):∃j≤z.1,(G j=G t∧p3_b q o w j=p3_b q o w t ∧p3_b q o w (J j)=p3_b q o
  w (t+1)) ∨
  (W j=G t∧p3_b q o w (J j)=p3_b q o w t∧p3_b q o w j=p3_b q o w (t+1)):=by
  rcases p3_5 q o w E _ _ (eF t lt T.le▸a3 t T lt)with⟨j,A,h⟩
  rw[← show p3_b q o w (t+1)=_ from dif_pos T,(B j (by omega)).2]at h
  exact⟨j, by omega, by simp only[G,W, show j<L by
                          omega,T, ↓reduceDIte,Option.map_some,Option.some.injEq];exact h⟩
 have nr {a b} (ha:a<L) (hb:b<L) (m:(a+1) % L=b) (e:G b=W a):False:=hw ⟨a,
  ha⟩ ⟨b,hb⟩ m.symm (by simpa[G,W,ha,hb,p3_e]using e)
 have b2:s=0:=by_contra fun sn=>by
  have hx:∃t',z.1+1<t'∧t'≤L∧∃b<s,p3_b q o w t'=p3_b q o w b :=
   ⟨L,by_contra fun g=>sn (H (by omega) hs (by rwa[show z.1+1=L by omega,Q]at O)).symm,
    le_rfl,0, by omega,Q⟩
  rcases Nat.find_spec hx with⟨_,_,b,hb,a1⟩; let t:=Nat.find hx-1
  have P:t<L:=by omega
  rw[show Nat.find hx=t+1 by omega]at a1
  have⟨a,ha,has,hva⟩:∃a≤z.1,s≤a∧p3_b q o w a=p3_b q o w t:=by
   rcases S t P (by omega)with⟨j,A,⟨_,h,_⟩|⟨_,h,_⟩⟩
   · exact⟨j,A,by_contra fun g => if e:t=z.1+1 then by
      have:=H A hs (h.trans (e▸O));omega
      else Nat.find_min hx (m:=t) (by omega) ⟨by omega,P.le,j, by omega,h.symm⟩,h⟩
   · refine⟨J j,(B j A).1,by_contra fun g => ?_,h⟩
     exact if e:t=z.1+1 then by have:=H (B j A).1 hs (h.trans (e▸O));omega
      else Nat.find_min hx (m:=t) (by omega) ⟨by omega,P.le,J j, by omega,h.symm⟩
  have a9:∀d<s,t+d<L∧p3_b q o w (t+d + 1)=p3_b q o w (s-1 - d) ∧G (t+d)=W (s-1 - d):=by
   intro d;induction d with
   | zero =>
    intro _;rcases S t P (by omega)with⟨j,A,⟨_,I,Z⟩|⟨U,I,Z⟩⟩
    · have :=H A ha (I.trans hva.symm);rcases Y A (H (B j A).1 (by omega) (Z.trans a1))with _|_ <;>
         omega
    · have V:j=s-1:=by
       have :=H A (by omega) (Z.trans a1);rcases Y A (H (B j A).1 ha (I.trans hva.symm))with _|_ <;>
          omega
      exact⟨P, by simp[←Z,V], by simpa[V]using U.symm⟩
   | succ d ih =>
    intro hds;rcases ih (by omega)with⟨_,vd,wd⟩
    have hl:t+(d+1)<L:=by_contra fun g=>by
     rw[show t+d + 1=L by omega,Q]at vd; have:=H (Nat.zero_le _) (by omega) vd;omega
    rcases S (t+d + 1) hl (by omega)with⟨j,A,⟨U,I,_⟩|⟨U,I,Z⟩⟩
    · have V:=H A (by omega) (I.trans vd)
      exact(nr (a:=t+d) (b:=t+d + 1) (by omega) (by omega) (p3_O (by omega))
       (by rw[←U,V];dsimp only[W];rw[wd];simp[W,G, show s-1 - d<L by omega,p3_n])).elim
    · have V:j=s-1 - (d+1):=by
       rcases Y A (H (B j A).1 (by omega) (I.trans vd))with _|_<;>omega
      exact⟨hl,V▸Z.symm,V▸U.symm⟩
  rcases a9 (s-1) (by omega)with⟨_,v0,w0⟩
  rw[Nat.sub_self]at v0 w0;rw[show t+(s-1)+1=t+s by omega]at v0
  have a2:G 0=W (t+(s-1)):=by
   dsimp only[W];rw[w0];dsimp only[W];cases G 0<;>simp[p3_n]
  by_cases he:t+s=L
  · exact nr (by omega) (by omega) (by simp[show t+(s-1)+1=L by omega]) a2
  rcases S (t+s) (by omega) (by omega)with⟨j,A,⟨U,I,_⟩|⟨_,I,_⟩⟩
  · exact nr (by omega) (by omega) (by
     rw[show t+(s-1)+1=t+s by
      omega];exact p3_O (by omega)) (U.symm.trans ((H A (Nat.zero_le _) (I.trans v0))▸a2))
  · rcases Y A (H (B j A).1 (Nat.zero_le _) (I.trans v0))with _|_<;>omega
 subst b2; let p:=z.1+1; have hp:1≤p:=Nat.succ_pos _
 have a5 (j) (A:j≤z.1):J j=(j+1) % p:=by
  by_cases e:j=z.1; · simp[J,e,p]
  simp[J,e,p3_O (show j+1<p by omega)]
 have a8:∀d,p+d≤L → p3_b q o w (p+d)=p3_b q o w (d % p) ∧∀u<p+d,G u=G (u % p) := fun d=>by
  induction d with
  | zero=>exact fun _=>⟨O, fun u hu=>by rw[p3_O hu]⟩
  | succ d ih =>
   intro hd;rcases ih (by omega)with⟨vd,wd⟩; have:=Nat.mod_lt d hp
   rcases S (p+d) hd (by omega)with⟨j,A,⟨U,I,Z⟩|⟨U,I,_⟩⟩
   · have V:=H A (by omega) (I.trans vd)
     exact⟨by rw[←add_assoc,←Z,a5 j A,V,Nat.mod_add_mod],
      fun u hu => if e:u=p+d then by rw[e,←U,V,Nat.add_mod_left]else wd u (by omega)⟩
   · have ep:j=(p+d-1) % p:=p3_V (k1:=p) (a:=1) (by omega) (Nat.mod_lt _ hp)
      (by have em:(j+1) % p=(p+d-1+1) % p:=by
           rw[←a5 j A,H (B j A).1 (by omega) (I.trans vd), show p+d-1+1=p+d by
            omega,Nat.add_mod_left]
          simpa[add_comm 1]using em)
     exact(nr (a:=p+d-1) (by omega) hd (by
      rw[show p+d-1+1=p+d by
       omega];exact p3_O hd) (U.symm.trans (congrArg (Option.map p3_e) ((congrArg G ep).trans (wd
        (p+d-1) (by omega)).symm)))).elim
 rcases a8 (L-p) (by omega)with⟨vL,wL⟩;rw[Nat.add_sub_of_le E,Q]at vL
 have:=Nat.mod_lt (L-p) hp
 exact⟨p,hp,(Nat.sub_add_cancel E)▸Nat.dvd_add (Nat.dvd_of_mod_eq_zero (H (Nat.zero_le _) (by omega)
  vL).symm) (dvd_refl p),⟨hp,E⟩,⟨⟨hp,E⟩,
  fun i=>by simpa[G,i.2,(Nat.mod_lt i.1 hp).trans_le E]using wL i.1 (by omega)⟩,b0,O⟩
open scoped Classical in
private lemma p3_a9 {r N L : ℕ} (w : Fin L → Bool × Fin r) (o : Fin N) (p : ℕ) : (N - L) *
 (univ.filter (p3_q w o p)).card ≤
  if p3_u w p then Fintype.card (Fin r → Perm (Fin N)) else 0 := by
 split_ifs with hwp;swap; · simp[filter_eq_empty_iff.2 fun _ _ (h:p3_q ..)=>hwp h.2.1]
 rcases hwp.1 with⟨T,U⟩
 have J:∀k t F u,t+k=p-1→(∀j,(F j).card≤t) →(N-L)*(univ.filter fun d=>p3_q w o p d∧p3_i d o w t=F∧
  p3_b d o w t=u).card ≤
   p3_h F:=by
  intro k;induction k with
  | zero =>
   intro t F u S E;obtain rfl:t=p-1:=by omega
   let q:=w ⟨p-1, by omega⟩
   by_cases hf:p3_x F u q
   · rw[filter_eq_empty_iff.2 fun _ _ ⟨⟨_,_,hn,_⟩,B,A⟩=>hn (B▸A ▸ hf)];simp
   exact(Nat.mul_le_mul_left _ (p3_Q fun d h=>by
    rcases(p3_F.1 h).2 with⟨⟨_,_,_,I⟩,B,A⟩
    exact p3_m ((p3_I ..).2 ⟨B▸p3_J d o w _, by
     have e:p3_b d o w (p-1+1)=_:=dif_pos (by omega)
     rw[←A,←e, show p-1+1=p by omega,I]⟩))).trans
    ((Nat.mul_le_mul_right _ (by have:=E q.2;omega)).trans (p3_3 F u q o hf))
  | succ k H =>
   intro t F u S E; have z:t<L:=by omega
   rw[card_eq_sum_card_fiberwise (t:=univ) (f := fun d=>permStep d u (w ⟨t,z⟩)) fun _ _ =>
     mem_univ _,mul_sum]
   exact(sum_le_sum (g := fun v=>p3_h (p3_f F u (w ⟨t,z⟩) v)) fun v _ =>
    (Nat.mul_le_mul_left _ (p3_Q (t:=univ.filter fun d=>p3_q w o p d∧p3_i d o w (t+1) =p3_f F u (w
     ⟨t,z⟩) v∧p3_b d o w (t+1)=v) fun d h=>by
     rcases p3_F.1 h with⟨Q,O⟩;rcases(p3_F.1 Q).2 with⟨P,B,A⟩
     have G:p3_b d o w (t+1)=v:=(dif_pos z).trans (A▸O)
     exact p3_m ⟨P,(dif_pos z).trans (by rw[B,A,G]),G⟩)).trans
    (H (t+1) _ v (by omega) (fun j=>by
     by_cases e:j=(w ⟨t,z⟩).2<;>[simpa[p3_f,e]using(card_insert_le _ _).trans (Nat.succ_le_succ (E
      _));simp[p3_f,e,(E j).trans t.le_succ]]))).trans (p3_4 F u (w ⟨t,z⟩) univ)
 simpa[p3_i,p3_b,p3_h,p3_p]using J (p-1) 0 (fun _ => ∅) o (Nat.zero_add _) (by simp)
open scoped Classical in
private lemma p3_b0 {r N L : ℕ} (w : Fin L → Bool × Fin r) (o : Fin N) : (N - L) ^ 2 *
 (univ.filter fun d : Fin r → Perm (Fin N) => 2 ≤ (p3_j d o w).card).card ≤
  L ^ 4 * Fintype.card (Fin r → Perm (Fin N)) := by
 let P (x:Fin L×Fin L) (d:Fin r→Perm (Fin N)):=x.1<x.2∧x.1∈p3_j d o w ∧x.2∈p3_j d o w
 refine(Nat.mul_le_mul_left _ ((p3_Q (t:=univ.biUnion fun x=>univ.filter (P x)) fun d h=>by
  rcases one_lt_card.1 (show 1<(p3_j d o w).card by
   have:=(p3_F.1 h).2;omega)with⟨a,U,b,Q,ne⟩
  exact mem_biUnion.2 ((lt_or_gt_of_ne ne).elim (fun g=>⟨(a,b), by simp[P,g,U,Q]⟩)
   fun g=>⟨(b,a), by simp[P,g,U,Q]⟩)).trans card_biUnion_le)).trans ?_
 rw[mul_sum];refine(sum_le_sum (g := fun _=>L^2*Fintype.card (Fin r →
  Perm (Fin N))) fun⟨a,b⟩ _ => ?_).trans (by simp;ring_nf;exact le_rfl)
 by_cases E:a<b;swap; · simp[P,E]
 let c (t:ℕ):=(if t≤a.1 then 1 else 0) + if t≤b.1 then 1 else 0
 have Y:∀k t F u V,t+k=L→(∀j,(F j).card≤t)→V.card≤t+1→(N-L)^c t *(univ.filter fun d=>P (a,b) d∧p3_i
  d o w t=F ∧
   p3_b d o w t=u∧p3_y d o w t=V).card≤L^c t*p3_h F:=by
  intro k;induction k with
  | zero =>
   intro t F _ _ ht _ _
   simpa[c, show ¬t≤a.1 by omega, show ¬t≤b.1 by
    omega,p3_h]using p3_Q fun d h=>p3_m ((p3_F.1 h).2.2.1▸p3_J d o w t)
  | succ k W =>
   intro t F u V ht z G; have A:t<L:=by omega
   let q:=w ⟨t,A⟩
   have T (v):(N-L)^c (t+1)*((univ.filter fun d=>P (a,b) d∧p3_i d o w t=F ∧p3_b d o w t=u∧p3_y d o w
    t=V).filter (fun d=>permStep d u q=v)).card≤L^c (t +1)*p3_h (p3_f F u q v) :=
    (Nat.mul_le_mul_left _ (p3_Q (t:=univ.filter fun d=>P (a,b) d∧p3_i d o w (t+1)=_ ∧p3_b d o w (t+
    1)=v∧p3_y d o w (t+1)=insert v V) fun d h=>by
     rcases p3_F.1 h with⟨Z,J⟩;rcases(p3_F.1 Z).2 with⟨p,I,B,O⟩
     have H:p3_b d o w (t+1)=v:=(dif_pos A).trans (B▸J)
     exact p3_m ⟨p,(dif_pos A).trans (by
      rw[I,B,H]),H, by simp[p3_y,range_add_one,←O,H]⟩)).trans
     (W (t+1) _ v (insert v V) (by omega) (fun j=>by
      by_cases e:j=q.2<;>[simpa[p3_f,e]using(card_insert_le _ _).trans (Nat.succ_le_succ (z _));
       simp[p3_f,e,(z j).trans t.le_succ]]) ((card_insert_le _ _).trans (Nat.succ_le_succ G)))
   by_cases J:t=a.1∨t=b.1;swap
   · rw[card_eq_sum_card_fiberwise (t:=univ) (f := fun d=>permStep d u q) fun _ _ =>
       mem_univ _,
      mul_sum, show c t=c (t+1)by dsimp only[c];split_ifs<;>omega]
     exact(sum_le_sum fun v _=>T v).trans (by
      rw[←mul_sum];exact Nat.mul_le_mul_left _ (p3_4 F u q univ))
   have S {d} (p:P (a,b) d):(⟨t,A⟩:Fin L)∈p3_j d o w:=J.elim (fun e=>(Fin.ext e:⟨t,A⟩=a)▸p.2.1) fun
    e=>(Fin.ext e:⟨t,A⟩=b)▸p.2.2
   by_cases hf:p3_x F u q
   · rw[filter_eq_empty_iff.2 fun _ _ ⟨p,I,B,_⟩=>(p3_F.1 (S p)).2.1 (I▸B ▸ hf)];simp
   rw[card_eq_sum_card_fiberwise (t:=V) (f := fun d=>permStep d u q) fun d h=>by
    rcases(p3_F.1 h).2 with⟨p,_,B,O⟩;simpa[p3_b,A,B,O]using(p3_F.1 (S p)).2.2,
    show c t=c (t+1)+1 by have:a.1<b.1:=E;dsimp only[c];split_ifs<;>omega,
    pow_succ',pow_succ',mul_sum]
   refine(sum_le_sum (g := fun _=>L^c (t+1)*p3_h F) fun v _ => ?_).trans (by
    rw[sum_const,smul_eq_mul,mul_assoc];exact Nat.mul_le_mul_right _ (by omega))
   rw[mul_assoc];refine(Nat.mul_le_mul_left _ (T v)).trans ?_
   rw[mul_left_comm];exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by
    have h:=z q.2;omega)).trans (p3_3 F u q v hf))
 simpa[show c 0=2 by
  simp[c],p3_i,p3_b,p3_y,p3_h,p3_p]using Y L 0 (fun _ =>
    ∅) o {o} (Nat.zero_add L) (by simp) (by simp)
open scoped Classical in
private lemma p3_8 {r M N : ℕ} (hr : 1 ≤ r) (hM : 1 ≤ M) (hN : 4 * M ≤ N) : ∑ o : Fin r →
 Perm (Fin N), (trace (permHashimotoMatrix o ^ (2 * M)) - (2 * (r : ℝ) - 1) ^ (2 * M)) ≤ (12 * ((2 *
  M : ℕ) : ℝ) ^ 4 * (2 * (r : ℝ)) ^ (2 * M) / N + 4 * r +
   2 * M * (2 * (r : ℝ)) ^ M) * Fintype.card (Fin r → Perm (Fin N)) := by
 let L:=2*M; let P:ℝ:=Fintype.card (Fin r→Perm (Fin N))
 set d:ℝ:=2*r; set q:ℝ:=d-1; have u:(0:ℝ)<N:=Nat.cast_pos.2 (by omega)
 have A:(0:ℝ)<((N-L:ℕ):ℝ):=Nat.cast_pos.2 (by omega)
 have h2N:(N:ℝ)≤2*((N-L:ℕ):ℝ):=by
  rw[Nat.cast_sub (by omega)];linarith [show(2*(L:ℝ))≤N by
   dsimp only[L];exact_mod_cast (show 2*(2*M)≤N by omega)]
 have V:1≤q:=by dsimp only[q,d];linarith [show(1:ℝ)≤r by exact_mod_cast hr]
 have E:0≤P:=(p3_C _);let v:=univ.filter fun w:Fin L→Bool×Fin r=>IsCyclicallyReducedWord w
 have I:(v.card:ℝ)=q^L+q:=by
  simpa[v,L,q,d,Nat.cast_sub (show 1≤2*r by omega)]using
   congrArg (Nat.cast (R:=ℝ)) (p3_1 r M hr hM)
 have S:(N:ℝ)/((N-L:ℕ):ℝ)≤1+2*L/N:=by
  rw[one_add_div u.ne',div_le_div_iff₀ A u]
  nlinarith [Nat.cast_sub (R:=ℝ) (show L≤N by omega),p3_C L]
 have G (w:Fin L→Bool×Fin r) (z:Fin N) (p:ℕ):((univ.filter (p3_q w z p)).card:ℝ) ≤
  if p3_u w p then P/((N-L:ℕ):ℝ)else 0:=by
  have h:((N-L:ℕ):ℝ)*(univ.filter (p3_q w z p)).card ≤ if p3_u w p then P else 0:=by
   simpa[P,apply_ite (Nat.cast (R:=ℝ))]using Nat.cast_le (α := ℝ).2 (p3_a9 w z p)
  split_ifs at h ⊢<;>[exact(le_div_iff₀' A).2 h;nlinarith]
 have U:∀w∈v,∀z:Fin N,((univ.filter fun o=>p3_b o z w L=z).card:ℝ)≤(1+6 *(L:ℝ)^4/N)*P/N+∑p∈Icc 1 M,
  if p3_u w p then 2*P/N else 0 :=fun w T z=>by
   have Y:((univ.filter fun o=>p3_b o z w L=z).card:ℝ)≤(univ.filter (p3_q w z L)).card +(∑p∈Icc 1 M,
    ((univ.filter (p3_q w z p)).card:ℝ)) +
    (univ.filter fun o=>2≤(p3_j o z w).card).card:=by
    norm_cast;refine(p3_Q (t:=(univ.filter (p3_q w z L)∪(Icc 1 M).biUnion fun p =>
      univ.filter (p3_q w z p))∪univ.filter fun o=>2≤(p3_j o z w).card) fun o h =>
        ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
         (Nat.add_le_add_left card_biUnion_le _)) _))
    by_cases J:2≤(p3_j o z w).card; · exact mem_union_right _ (p3_m J)
    have H:=(p3_F.1 T).2; have hc:=(p3_F.1 h).2
    have:1≤(p3_j o z w).card:=by_contra fun g=>absurd (p3_7 H le_rfl (fun t ht _ m =>
      g (card_pos.2 ⟨⟨t,ht⟩,m⟩)) (Nat.zero_le L) le_rfl hc.symm) (by omega)
    rcases p3_a8 H hc (by omega)with⟨p,B,⟨c,he⟩,hv⟩
    exact mem_union_left _ (if e:p=L then mem_union_left _ (p3_m (e▸hv))
     else mem_union_right _ (mem_biUnion.2 ⟨p,mem_Icc.2 ⟨B, by
      have:2≤c:=by rcases c with _|_|c<;>omega
      have:=Nat.mul_le_mul_left p this;omega⟩,p3_m hv⟩))
   have Z:P/((N-L:ℕ):ℝ)≤(1+2*(L:ℝ)^4/N)*P/N:=by
    rw[show P/((N-L:ℕ):ℝ)=(N:ℝ)/((N-L:ℕ):ℝ)*(P/N)by field_simp [u.ne'],mul_div_assoc]
    exact p3_R (S.trans (by gcongr;exact le_self_pow₀ (by exact_mod_cast (show 1≤L by
                                                            omega)) (by omega))) (div_nonneg E u.le)
   have b2:((univ.filter fun o=>2≤(p3_j o z w).card).card:ℝ)≤4*(L:ℝ)^4/N*P /N:=by
    rw[div_mul_eq_mul_div,div_div,←sq,le_div_iff₀ (sq_pos_of_pos u)]
    have a:((N-L:ℕ):ℝ)^2*(univ.filter fun o=>2≤(p3_j o z w).card).card ≤
     (L:ℝ)^4*P:=by simpa[P]using Nat.cast_le (α := ℝ).2 (p3_b0 w z)
    nlinarith [p3_R (by nlinarith:(N : ℝ)^2≤4*((N -
                         L:ℕ):ℝ)^2) (p3_C (univ.filter fun o=>2≤(p3_j o z w).card).card)]
   have b3:P/((N-L:ℕ):ℝ)≤2*P/N:=by rw[div_le_div_iff₀ A u];nlinarith
   have cL:((univ.filter (p3_q w z L)).card:ℝ)≤(1+2*(L:ℝ)^4/N)*P/N :=
     (G w z L).trans (by split_ifs;exacts[Z,(div_nonneg E A.le).trans Z])
   linarith [cL,sum_le_sum (s:=Icc 1 M) (g := fun p => if p3_u w p then 2*P /
    N else 0) fun p _=>(G w z p).trans (by split_ifs<;>[exact b3;exact le_rfl]),
    show(1+2*(L:ℝ)^4/N)*P/N+4*(L:ℝ)^4/N*P/N=(1+6*(L:ℝ)^4 /N)*P/N by ring]
 have W:=sum_le_sum (s:=v) fun w T=>sum_le_sum (s:=(univ:Finset (Fin N))) fun z _ =>
   U w T z
 simp only[sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _
  u.ne']at W
 have J:∑w∈v,(N:ℝ)*∑p∈Icc 1 M,(if p3_u w p then 2*P/N else 0)≤2*M * d^M *P:=by
  simp_rw[mul_sum,mul_ite,mul_zero,mul_div_cancel₀ _ u.ne'];rw[sum_comm]
  refine(sum_le_sum (g := fun _=>d^M*(2*P)) fun p hp =>
    ?_).trans (by simp[Nat.card_Icc];linarith)
  rcases mem_Icc.1 hp with⟨B,O⟩;rw[←sum_filter,sum_const,nsmul_eq_mul]
  refine p3_R ((?_:_≤d^p).trans (pow_le_pow_right₀ (by linarith) O)) (by linarith)
  dsimp only[d];exact_mod_cast (card_le_card_of_injOn (fun(w:Fin L→_) (j:Fin p)=>w ⟨j.1,
   by omega⟩) (fun _ _=>mem_univ _) fun a h1 b J e=>funext fun i =>
    let pa:p3_u a p:=(p3_F.1 h1).2; let pb:p3_u b p :=(p3_F.1 J).2;(pa.2 i).trans ((congrFun e ⟨i.1
     % p,
       Nat.mod_lt _ B⟩).trans (pb.2 i).symm)).trans (by simp)
 have Q:(v.card:ℝ)≤2*d^L:=by
  rw[I];linarith [le_self_pow₀ V (show L≠0 by omega),p3_G (by linarith) (show q≤d by linarith) L]
 have h3:(v.card:ℝ)*((1+6*(L:ℝ)^4/N)*P)-P*q^L ≤(12*(L:ℝ)^4*d^L/N+4*r)*P:=by
  rw[show(v.card:ℝ)*((1+6*(L:ℝ)^4/N)*P)-P*q^L =(v.card-q^L+v.card*(6*(L:ℝ)^4/N))*P by ring]
  refine p3_R ?_ E
  have:(v.card:ℝ)*(6*(L:ℝ)^4/N)≤2*d^L*(6*(L:ℝ)^4/N) :=
    p3_R Q (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (p3_C L) 4)) u.le)
  have:2*d^L*(6*(L:ℝ)^4/N)=12*(L:ℝ)^4*d^L/N:=by ring
  rw[I]at *;dsimp only[q,d]at *;linarith
 rw[sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul, show ∑o:Fin r→Perm (Fin N),trace
  (permHashimotoMatrix o^L)=∑w∈v,∑z:Fin N,((univ.filter fun o=>p3_b o z w L =
   z).card:ℝ)by
   simp_rw[p3_a5 (show 1≤L by omega)];rw[sum_comm]
   exact sum_congr rfl fun _ _=>sum_comm.trans (sum_congr rfl fun _ _=>by
    rw[card_filter,Nat.cast_sum];simp)]
 dsimp only[L]at h3 W ⊢;linarith
private lemma p3_M {r m : ℕ} (hr : 32 ≤ r) (hm : 1 ≤ m) : 16 * m ≤ (2 * r) ^ m :=
  ((Nat.mul_le_mul (Nat.le_self_pow (by omega) 16) ((p3_P m).trans (p3_W (by norm_num) m))).trans_eq
   (mul_pow 16 4 m).symm).trans (p3_W (by omega) m)
open scoped Classical in
private lemma p3_b1 {r k : ℕ} (j : 32 ≤ r) (hk : 1 ≤ k) :
 let m:=4*k; let N:=(2*r)^(2*m)
 ∑e:Fin r→Perm (Fin N),(trace (permHashimotoMatrix e^(2*m))-(2*(r:ℝ)-1)^(2 *m)) ≤
  (2*r:ℝ)^(3*m)*Fintype.card (Fin r→Perm (Fin N)):=by
 intro m N; let d:ℝ:=2*r
 have p:64≤d:=by dsimp only[d];exact_mod_cast (show 64≤2*r by omega)
 have o {a b} (h:a≤b):d^a≤d^b:=pow_le_pow_right₀ (by linarith) h
 have hm:16*(m:ℝ)≤d^m:=by dsimp only[d];exact_mod_cast p3_M j (show 1≤m by omega)
 refine(p3_8 (by omega) (by omega) ((by omega:4*m≤16*m).trans ((p3_M j (by omega)).trans
  (Nat.pow_le_pow_right (by omega) (by omega))))).trans (p3_R ?_ (p3_C _))
 rw[show(N:ℝ)=d^(2*m)by
  simp[N,d],mul_div_cancel_right₀ _ (pow_pos (by linarith) _).ne']
 have h1:((2*m:ℕ):ℝ)^4≤d^(2*m):=(p3_G (b:=d^(2*k)) (p3_C _) (by
   have q:16*((2*k:ℕ):ℝ)≤d^(2*k):=by
    dsimp only[d];exact_mod_cast p3_M j (by omega)
   push_cast [m]at q ⊢;linarith) 4).trans_eq (by rw[←pow_mul];congr 1;omega)
 have h2:64*d^(2*m)≤d^(3*m):=by
  rw[show 3*m=m+2*m by omega,pow_add]
  exact p3_R (p.trans (le_self_pow₀ (by linarith) (by omega))) (pow_nonneg (by linarith) _)
 have h3:16*(m:ℝ)*d^m≤d^(2*m):=by
  rw[two_mul,pow_add];nlinarith [pow_nonneg (by linarith:0≤d) m]
 linarith [o (show 1≤2*m by omega),pow_one d, show 4*(r:ℝ)=2*d by dsimp only[d];ring]
private lemma p3_T {R : Type*} [CommRing R] [Algebra ℝ R] (q : ℝ) (a b : R) (d : a * b =
 algebraMap ℝ R q) : ∀ k, aeval (a + b) (sphericalChebT q k) = a ^ k + b ^ k
 | 0=>by simp[sphericalChebT,←one_add_one_eq_two]
 | 1=>by simp[sphericalChebT]
 | k+2=>by simp only[sphericalChebT,map_sub,map_mul,aeval_X,aeval_C,
                p3_T q a b d (k+1),p3_T q a b d k,←d];ring
private noncomputable def p3_r (q : ℝ) (M : ℕ) (x : ℝ) : ℝ:=if 2*√q < |x| then((|x| + √(x^2 -
 4*q))/2)^(2*M)else 0
private lemma p3_b2 {q : ℝ} (o : 0 ≤ q) (M : ℕ) (x : ℝ) :
 p3_r q M x - 2 * q ^ M ≤ eval x (sphericalChebT q (2 * M)) := by
 dsimp only[p3_r];split_ifs with h
 · have d:4*q<x^2:=by
    have w:=pow_lt_pow_left₀ h (by linarith [sqrt_nonneg q]) (by norm_num:2≠0)
    rw[sq_abs,mul_pow,sq_sqrt o]at w;linarith
   let s:ℝ := if 0≤x then 1 else -1
   have p:s^2=1∧s * |x| = x:=by
    dsimp only[s];split_ifs with g<;>simp[abs_of_nonneg,abs_of_neg,g,not_le.1]
   let a:=(|x| + √(x^2-4*q))/2; let b:=(|x| - √(x^2-4*q))/2
   have e:=p3_T (R:=ℝ) q (s*a) (s*b) (by
    change _=q;dsimp only[a,b];nlinarith [p.1,sq_abs x,sq_sqrt (sub_nonneg.2 d.le)]) (2*M)
   rw[coe_aeval_eq_eval, show s*a+s*b=x by
    dsimp only[a,b];linarith [p.2],mul_pow,pow_mul s,p.1,one_pow,one_mul]at e
   rw[e];linarith [Even.pow_nonneg ⟨M,two_mul M⟩ (s*b),pow_nonneg o M]
 · have d:0≤4*q-x^2:=by have:=p3_G (abs_nonneg x) (not_lt.1 h) 2;rw[sq_abs,mul_pow,sq_sqrt
                         o]at this;linarith
   let z:ℂ:=⟨x/2,√(4*q-x^2)/2⟩
   have j:Complex.normSq z=q:=by simp only[z,Complex.normSq_mk];nlinarith [sq_sqrt d]
   have v:=p3_T (R:=ℂ) q z (star z) (by simpa[j]using Complex.mul_conj z) (2*M)
   rw[show z+star z=algebraMap ℝ ℂ x from Complex.ext (by simp[z]) (by simp[z]),
    aeval_algebraMap_apply,coe_aeval_eq_eval]at v
   have u : ‖((eval x (sphericalChebT q (2*M)):ℝ):ℂ)‖ ≤ 2*q^M:=by
    rw[show((eval x (sphericalChebT q (2*M)):ℝ):ℂ) =
     _ from v];exact(norm_add_le ..).trans_eq (by simp[Complex.norm_def,j,pow_mul,sq_sqrt o,
                                                     ←two_mul])
   rw[Complex.norm_real,norm_eq_abs]at u;linarith [(abs_le.1 u).1]
private lemma p3_D {r N : ℕ} (d : Fin r → Perm (Fin N)) : (permAdjMatrix d).IsHermitian := by
 ext u v;simp only[conjTranspose_apply,star_trivial,permAdjMatrix]
 exact congrArg Nat.cast (card_bij (fun p _=>p3_e p) (fun _ h=>by simpa[←p3_E]using h) (fun _ _ _ _
  e=>by simpa[p3_n]using congrArg p3_e e)
  fun p h=>⟨p3_e p, by simpa[←p3_E]using h,p3_n p⟩)
private lemma p3_9 {r N : ℕ} (d : Fin r → Perm (Fin N)) (i : Fin N) :
 let h:=p3_D d
 (h.eigenvalues i-2*r)*inner ℝ (h.eigenvectorBasis i) (WithLp.toLp 2 fun _=>1)=0:=by
 intro h
 have j:(permAdjMatrix d).mulVec (fun _=>(1:ℝ))=(2*r:ℝ) • fun _=>1:=by
  ext u;simp only[mulVec,dotProduct,mul_one,Pi.smul_apply,smul_eq_mul,permAdjMatrix,←Nat.cast_sum,
   ←card_eq_sum_card_fiberwise (f:=permStep d u) fun _ _ =>
     mem_univ _];simp[two_mul]
 have e:=congrArg (dotProduct (h.eigenvectorBasis i).ofLp) j
 rw[dotProduct_mulVec,←mulVec_transpose, show(permAdjMatrix d)ᵀ = permAdjMatrix d by
  simpa using h.eq,h.mulVec_eigenvectorBasis i,smul_dotProduct,dotProduct_smul]at e
 simp only[PiLp.inner_apply,RCLike.inner_apply,conj_trivial,dotProduct,smul_eq_mul,mul_comm
  (1:ℝ)]at e ⊢
 linarith
private noncomputable def p3_z {r N : ℕ} (d : Fin r → Perm (Fin N)) (M : ℕ) : ℝ:=(∑i,p3_r (2 *
 r-1) M ((p3_D d).eigenvalues i))-(2*(r:ℝ)-1)^(2*M)
private lemma p3_a0 {r N : ℕ} (w : 2 ≤ r) (v : 1 ≤ N) (j : Fin r → Perm (Fin N)) (M : ℕ) : ∃ d,
 inner ℝ ((p3_D j).eigenvectorBasis d) (WithLp.toLp 2 fun _ => 1) ≠ 0 ∧
  p3_z j M = ∑ i ∈ univ.erase d, p3_r (2 * r - 1) M ((p3_D j).eigenvalues i) := by
 classical
 let o:=p3_D j; let e:EuclideanSpace ℝ (Fin N):=WithLp.toLp 2 fun _=>1
 obtain⟨d,hi₀⟩:∃i,inner ℝ (o.eigenvectorBasis i) e≠0:=by_contra fun h=>by
  push Not at h; have s:=o.eigenvectorBasis.sum_inner_mul_inner e e
  have A:∀i,inner ℝ e (o.eigenvectorBasis i)=0 := fun i=>(real_inner_comm ..).trans (h i)
  simp only[A,zero_mul,sum_const_zero]at s;have:(0:ℝ)=N:=s.trans (by rw[PiLp.inner_apply];simp[e])
  linarith [show(1:ℝ)≤N by exact_mod_cast v]
 have p:o.eigenvalues d=2*r:=sub_eq_zero.1 ((mul_eq_zero.1 (p3_9 j d)).resolve_right hi₀)
 refine⟨d,hi₀,sub_eq_of_eq_add' ?_⟩
 change(∑i,p3_r (2*r-1) M (o.eigenvalues i))=_
 rw[←add_sum_erase univ (fun i=>p3_r (2*r-1) M (o.eigenvalues i)) (mem_univ d)];congr 1
 set q:ℝ:=2*r-1; have hq:3≤q:=by
  dsimp only[q];linarith [show(2:ℝ)≤r by exact_mod_cast w]
 have z:2*(r:ℝ)=q+1:=by dsimp only[q];ring
 have u:2*√q < |q+1|:=by
  rw[abs_of_pos (by linarith),←sqrt_sq (by norm_num:(0 : ℝ)≤2),←sqrt_mul (by norm_num),
   ←sqrt_sq (by linarith:0≤q+1)]
  exact sqrt_lt_sqrt (by linarith) (by nlinarith)
 rw[p,z,p3_r,if_pos u,abs_of_pos (by linarith), show(q+1)^2-4*q=(q-1)^2 by ring,
  sqrt_sq (by linarith), show(q+1 + (q-1))/2=q by ring]
private lemma p3_b3 {r N M : ℕ} (z : 1 ≤ r) (d : Fin r →
 Perm (Fin N)) (u : trace (permHashimotoMatrix d ^ (2 * M)) = (2 * (r : ℝ) - 2) * N +
  trace (aeval (permAdjMatrix d) (sphericalChebT (2 * r - 1) (2 * M)))) : p3_z d M ≤
   trace (permHashimotoMatrix d ^ (2 * M)) - (2 * (r : ℝ) - 1) ^ (2 * M) +
  2 * N * (2 * (r : ℝ) - 1) ^ M := by
 let e:=p3_D d; set q:ℝ:=2*r-1; let P:=sphericalChebT q (2*M)
 have w:(1:ℝ)≤r:=by exact_mod_cast z
 have A:aeval (diagonal e.eigenvalues) P=diagonal fun i=>eval (e.eigenvalues i) P:=by
  induction P using Polynomial.induction_on' with
  | add p s hp hs=>simp[hp,hs,diagonal_add]
  | monomial n a =>
   ext i j;rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,diagonal_pow]
   by_cases h:i=j<;>simp[diagonal,h]
 let U:=(e.eigenvectorUnitary:Matrix (Fin N) (Fin N) ℝ)
 have o:trace (aeval (permAdjMatrix d) P)=∑i,eval (e.eigenvalues i) P:=by
  rw[show aeval (permAdjMatrix d) P=U*aeval (diagonal e.eigenvalues) P*star U by
   conv_lhs=>rw[show permAdjMatrix d=U*diagonal e.eigenvalues*star U by
    simpa[U,Unitary.conjStarAlgAut_apply]using e.spectral_theorem]
   simpa[U,Unitary.conjStarAlgAut_apply]using aeval_algHom_apply (Unitary.conjStarAlgAut ℝ (Matrix
    (Fin N) (Fin N) ℝ) e.eigenvectorUnitary).toAlgEquiv.toAlgHom _ P,
   trace_mul_comm,←mul_assoc,Unitary.coe_star_mul_self,one_mul,A,trace_diagonal]
 have v:=sum_le_sum (s:=univ) fun i _=>p3_b2 (show 0≤q by linarith) M (e.eigenvalues i)
 simp only[sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]at v
 rw[p3_z,u,o];nlinarith [p3_C N]
private lemma p3_b4 {r k : ℕ} (hr : 32 ≤ r) (hk : 1 ≤ k) (h : Fin r → Perm (Fin ((2 * r) ^ (2 * (4 *
 k))))) (S : p3_z h (4 * (4 * k)) ≤ 30 * (8 * ((4 * k : ℕ) : ℝ)) ^ 4 * (2 * (r : ℝ)) ^ (6 * (4 *
  k))) (v : Fin ((2 * r) ^ (2 * (4 * k))) → ℝ) (Y : univ.sum v = 0) :
 |∑ x, v x * (permAdjMatrix h).mulVec v x| ≤
  (5 / 2 : ℝ) * (2 * (r : ℝ)) ^ ((3 : ℝ) / 4) * ∑ x, v x ^ 2 := by
 classical
 let m:=4*k; let N:=(2*r)^(2*m); let d:ℝ:=2*r; let q:ℝ:=d-1
 have hd:64≤d:=by dsimp only[d];exact_mod_cast (show 64≤2*r by omega)
 let R:=d^((3:ℝ)/4); have B:0<R:=rpow_pos_of_pos (by linarith) _
 have O (a:ℕ):R^a=d^((3:ℝ)/4*a):=by rw[←rpow_natCast,←rpow_mul (by linarith)]
 have G:R^4=d^3:=by rw[O 4];norm_num
 have A:p3_z h (4*m)<(2*R)^(8*m):=by
  have J (t:ℕ):30*(t+32:ℝ)^4<2^(t+32):=by
   induction t with
   | zero=>norm_num
   | succ t ih =>
    have:=p3_G (by linarith [p3_C t]) (show(t+32:ℝ)+1≤9/8*(t+32)by linarith [p3_C t]) 4
    rw[Nat.add_right_comm,pow_succ' (2:ℝ),
     Nat.cast_succ];rw[mul_pow]at this;nlinarith [pow_nonneg (by
      linarith [p3_C t]:(0:ℝ)≤t+32) 4]
  have P:=J (8*m-32)
  rw[show(32:ℝ)=(32:ℕ)by norm_num,←Nat.cast_add,Nat.sub_add_cancel (by omega)]at P
  refine S.trans_lt ((mul_lt_mul_of_pos_right (by simpa[m,
                                                   Nat.cast_mul]using P) (pow_pos (by linarith)
                                                    _)).trans_eq ?_)
  symm;rw[mul_pow,O, show(3:ℝ)/4*(8*m:ℕ)=(6*m:ℕ)by push_cast;ring,rpow_natCast]
 have V:4*q≤R^2:=by
  dsimp only[q];linarith [le_of_sq_le_sq (a:=4*d) (by
   rw[←pow_mul,G];nlinarith) (sq_nonneg R)]
 rcases p3_a0 (by omega) (Nat.one_le_pow _ _ (by omega)) h (4*m)with⟨o,z₀,L⟩
 let p:=p3_D h; let b:=p.eigenvectorBasis
 have E:∀i≠o, |p.eigenvalues i| ≤ 5/2*R := fun i z=>by_contra fun g=>by
  set x:=p.eigenvalues i
  have hx:25/4*R^2<x^2:=by
   have:=pow_lt_pow_left₀ (not_le.1 g) (by linarith) (by norm_num:2≠0);rw[sq_abs,mul_pow]at this;
    linarith
  have Q:2*√q < |x|:=by
   nlinarith [sq_sqrt (by dsimp only[q];linarith:0≤q),sqrt_nonneg q,sq_abs x,sq_pos_of_pos B]
  have U:3/2*R<√(x^2-4*q):=by
   nlinarith [sq_sqrt (by nlinarith:0≤x^2-4*q),sqrt_nonneg (x^2-4*q),sq_pos_of_pos B]
  have T:(2*R)^(8*m)<p3_r q (4*m) x:=by
   rw[p3_r,if_pos Q, show 2*(4*m)=8*m by
    omega];exact pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  exact A.not_ge (T.le.trans (L▸single_le_sum (f := fun j=>p3_r q (4 *m) (p.eigenvalues j)) (fun _
   _=>by
    dsimp only[p3_r];split_ifs;exacts[pow_nonneg (div_nonneg (add_nonneg (abs_nonneg _) (sqrt_nonneg
     _)) zero_le_two) _,le_rfl]) (mem_erase.2 ⟨z,mem_univ i⟩)))
 let w:EuclideanSpace ℝ (Fin N):=WithLp.toLp 2 v
 let e:EuclideanSpace ℝ (Fin N):=WithLp.toLp 2 fun _=>1
 have H:inner ℝ (b o) w=0:=by
  have s:=(b.sum_inner_mul_inner e w).symm
  rw[show inner ℝ e w=0 by
   simpa[PiLp.inner_apply,e,w]using Y,sum_eq_single o (fun i _ z=>by
   have W:p.eigenvalues i≠d := fun eq=>by
    have g:d≤5/2*R:=by simpa[eq,abs_of_pos (by linarith:0<d)]using E i z
    have:=p3_G (by linarith) g 4
    rw[mul_pow (5/2:ℝ) R,G, show d^4=d*d^3 by
     ring]at this;nlinarith [pow_pos (by linarith:0<d) 3]
   rw[real_inner_comm,(mul_eq_zero.1 (p3_9 h i)).resolve_left (sub_ne_zero.2 W),
    zero_mul]) (by simp)]at s
  exact(mul_eq_zero.1 s.symm).resolve_left fun g=>z₀ (by rwa[real_inner_comm])
 let u:EuclideanSpace ℝ (Fin N):=WithLp.toLp 2 ((permAdjMatrix h).mulVec v)
 have I (i):inner ℝ (b i) u=p.eigenvalues i*inner ℝ (b i) w:=by
  simp only[PiLp.inner_apply,RCLike.inner_apply,conj_trivial,u,w]
  change dotProduct ((permAdjMatrix h).mulVec v) (b i).ofLp=_
  rw[dotProduct_comm,dotProduct_mulVec,←mulVec_transpose, show(permAdjMatrix h)ᵀ =
   permAdjMatrix h by
   simpa using p.eq,p.mulVec_eigenvectorBasis i,smul_dotProduct,smul_eq_mul,dotProduct_comm,
    dotProduct]
 rw[show ∑x,v x*(permAdjMatrix h).mulVec v x=inner ℝ w u by
  rw[PiLp.inner_apply];exact sum_congr rfl fun _ _=>by simp[w,u,mul_comm],
  ←b.sum_inner_mul_inner w u, show ∑x,v x^2=inner ℝ w w by
   rw[PiLp.inner_apply];exact sum_congr rfl fun _ _=>by simp[w,sq],
  ←b.sum_inner_mul_inner w w,mul_sum]
 refine(abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
 rw[show inner ℝ w (b i)=inner ℝ (b i) w from real_inner_comm ..,I i]
 by_cases z:i=o; · subst z;rw[H];simp
 rw[show inner ℝ (b i) w*(p.eigenvalues i*inner ℝ (b i) w)=p.eigenvalues i *
  inner ℝ (b i) w^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg (inner ℝ (b i) w))]
 rw[show inner ℝ (b i) w*inner ℝ (b i) w=inner ℝ (b i) w^2 by ring];exact p3_R (E i z) (sq_nonneg _)
private lemma p3_a1 {x c : ℝ} (d : 0 ≤ x) (h : c ^ 4 ≤ x ^ 3) : c ≤ x ^ ((3 : ℝ) / 4) :=
  by_contra fun g =>
    h.not_gt ((pow_lt_pow_left₀ (not_le.1 g) (rpow_nonneg d _) (by norm_num)).trans_eq' (by
     rw[←rpow_natCast,←rpow_mul d];norm_num))
private lemma p3_Y {N : ℕ} {F : Finset (Fin N)} (h : F.card < N) : ∃ x, x ∉ F :=
 let⟨x,_,hx⟩:=exists_mem_notMem_of_card_lt_card (t:=univ) (by simpa using h);⟨x,hx⟩
private def p3_A {r N l : ℕ} (d : Fin r → Perm (Fin N)) (v : Fin l → Fin N) (w : Fin l →
 Bool × Fin r) : Prop:=1≤l∧Injective v∧IsCyclicallyReducedWord w∧∀i,
  permStep d (v i) (w i)=v (p3_a i)
private lemma p3_U {r N l : ℕ} {d : Fin r → Perm (Fin N)} {v : Fin l → Fin N} {w : Fin l →
 Bool × Fin r} (o : p3_A d v w) :
 Injective fun i => p3_d d (v i) (w i):=fun a b e=>by
 have p:=o.2.2.2 a; have q:=o.2.2.2 b;dsimp only[p3_d]at e
 rcases wa:w a with⟨_|_,j⟩<;>rcases wb:w b with⟨_|_,j'⟩
 all_goals rw[wa,wb]at e;rcases Prod.mk.inj e with⟨rfl,h⟩;simp only[↓reduceIte,
  Bool.false_eq_true]at h
 exacts[o.2.1 h,
  (o.2.2.1 a b (congrArg Fin.val (o.2.1 (((d j).eq_symm_apply.1 h).symm.trans (wa▸p)))) (by
   simp[wa,wb])).elim,
    (o.2.2.1 b a (congrArg Fin.val (o.2.1 (((d j).eq_symm_apply.1 h.symm).symm.trans (wb▸q)))) (by
     simp[wa,wb])).elim,o.2.1 ((d j).symm.injective h)]
open scoped Classical in
private noncomputable def p3_t {r N l : ℕ} (d : Fin r → Perm (Fin N)) (v : Fin l →
 Fin N) (w : Fin l → Bool × Fin r) : Finset (Fin r × Fin N):=univ.image fun i =>
   p3_d d (v i) (w i)
open scoped Classical in
private noncomputable def p3_k {r N : ℕ} (d : Fin r →
 Perm (Fin N)) (E : Finset (Fin r × Fin N)) : Finset (Fin N):=E.biUnion fun e=>{e.2,d e.1 e.2}
open scoped Classical in
private lemma p3_K {r N l : ℕ} {d : Fin r → Perm (Fin N)} {v : Fin l → Fin N} {w : Fin l →
 Bool × Fin r} (j : p3_A d v w) :
 p3_k d (p3_t d v w) = univ.image v := by
 ext z;simp only[p3_k,p3_t,mem_biUnion,mem_image,mem_univ,true_and,mem_insert,mem_singleton,
  exists_exists_eq_and]
 refine⟨?_, fun⟨i,h⟩=>⟨i, by subst h;rcases w i with⟨_|_,_⟩<;>simp[p3_d]⟩⟩
 rintro⟨i,rfl|rfl⟩<;>(have h:=j.2.2.2 i;rcases e:w i with⟨_|_,_⟩<;>rw[e]at h)
 exacts[⟨i,rfl⟩,⟨p3_a i,h.symm⟩,⟨p3_a i,h.symm⟩,⟨i, by simp[p3_d]⟩]
open scoped Classical in
private noncomputable def p3_g {r N : ℕ} (d : Fin r →
 Perm (Fin N)) (K : ℕ) : Finset (Finset (Fin r × Fin N)):=univ.filter fun E=>∃l≤K,
  ∃(v:Fin l→Fin N) (w:Fin l→Bool×Fin r),p3_A d v w∧E=p3_t d v w
open scoped Classical in
private def p3_N {r N : ℕ} (d : Fin r → Perm (Fin N)) (K : ℕ) : Prop:=∀A∈p3_g d K,
 ∀B∈p3_g d K,A≠B→Disjoint (p3_k d A) (p3_k d B)
private lemma p3_a2 {r k : ℕ} (hr : 32 ≤ r) (hk : 1 ≤ k) :
 4 * k ≤ 64 ^ k ∧ 2 * (4 * k * (4 * k)) ≤ (2 * r) ^ (2 * (4 * k)) := by
 have d:4*k≤64^k :=
   (Nat.mul_le_mul (le_trans (by norm_num) (Nat.le_self_pow (by omega) 32)) (p3_P k)).trans_eq
    (mul_pow 32 2 k).symm
 refine⟨d,(Nat.mul_le_mul (le_trans (by norm_num) (Nat.le_self_pow (show k≠0 by
  omega) 64)) (Nat.mul_le_mul d d)).trans ?_⟩
 simp only[←pow_add];exact(p3_W (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
open scoped Classical in
private lemma p3_a3 {a : Type*} [Fintype a] {r N s K : ℕ} (A : s ≤ K) (e : K < N) (z : 2 * (s * K) ≤
 N) (u h : a → Fin s → Fin N) (q : a → Fin s → Bool × Fin r) : ∑ x : a,
  ((univ.filter fun d : Fin r → Perm (Fin N) => (∀ i, permStep d (u x i) (q x i) = h x i) ∧
   Injective fun i => p3_d d (u x i) (q x i)).card : ℝ) ≤
  2 * Fintype.card a / (N : ℝ) ^ s * Fintype.card (Fin r → Perm (Fin N)) := by
 have j:(0:ℝ)<(N:ℝ)^s:=pow_pos (Nat.cast_pos.2 (by omega)) s
 have o:(0:ℝ)<((N-K:ℕ):ℝ)^s:=pow_pos (Nat.cast_pos.2 (by omega)) s
 refine(sum_le_sum (g := fun _=>(Fintype.card (Fin r→Perm (Fin N)):ℝ)/((N - K:ℕ):ℝ)^s) fun x _ =>
    (le_div_iff₀' o).2 (by exact_mod_cast p3_a7 A e.le (u x) (h x) (q x))).trans ?_
 rw[sum_const,card_univ,nsmul_eq_mul,mul_div_assoc',div_mul_eq_mul_div,div_le_div_iff₀ o j]
 nlinarith [mul_le_mul_of_nonneg_left (show(N:ℝ)^s≤2*((N-K:ℕ):ℝ)^s by
  have p:(0:ℝ)<N:=Nat.cast_pos.2 (by omega)
  have w (t:ℕ):1-t*((K:ℝ)/N)≤(1-(K:ℝ)/N)^t:=by
   induction t with
   | zero=>simp
   | succ t v=>rw[pow_succ,
                  Nat.cast_succ];nlinarith [p3_R v (sub_nonneg.2 (div_le_one_of_le₀ (Nat.cast_le.2
                   e.le) p.le)),mul_nonneg (p3_C t) (sq_nonneg ((K:ℝ)/N))]
  have:(s:ℝ)*((K:ℝ)/N)≤1/2:=by
   rw[←mul_div_assoc,div_le_div_iff₀ p (by norm_num)];linarith [show 2*((s:ℝ)*K)≤N by
    exact_mod_cast z]
  rw[show((N-K:ℕ):ℝ)^s=(N:ℝ)^s*(1-(K:ℝ)/N)^s by
   rw[←mul_pow,mul_sub,mul_one,mul_div_cancel₀ _ p.ne',Nat.cast_sub e.le]]
  nlinarith [mul_le_mul_of_nonneg_left (by linarith [w s]:(1/2:ℝ)≤(1-(K:ℝ) /N)^s) j.le]) (mul_nonneg
  (p3_C (Fintype.card a)) (p3_C (Fintype.card (Fin r→Perm (Fin N)))))]
open scoped Classical in
private lemma p3_b5 {r k : ℕ} (z : 32 ≤ r) (B : 1 ≤ k) :
 let N:=(2*r)^(2*(4*k))
 ∑d:Fin r→Perm (Fin N),((p3_g d (2*k)).card:ℝ) ≤
  4*(2*r:ℝ)^(2*k)*Fintype.card (Fin r→Perm (Fin N)):=by
 intro N; let K:=2*k; let P:ℝ:=Fintype.card (Fin r→Perm (Fin N))
 have o:2*(K*K)≤N:=(by dsimp only[K];nlinarith:2*(K*K)≤2*(4*k * (4 *k))).trans (p3_a2 z B).2
 refine((sum_le_sum (g := fun d=>∑l∈Icc 1 K,((univ.filter fun x :(Fin l→Fin N)×(Fin l→Bool×Fin
  r)=>p3_A d x.1 x.2).card:ℝ)) fun d _=>by
  norm_cast;refine(p3_Q fun E q => ?_).trans (card_biUnion_le.trans (sum_le_sum fun _ _ =>
    card_image_le (f := fun x:_×_=>p3_t d x.1 x.2)))
  rcases(p3_F.1 q).2 with⟨l,j,v,w,p,rfl⟩
  exact mem_biUnion.2 ⟨l,mem_Icc.2 ⟨p.1,j⟩,mem_image.2 ⟨(v,w),p3_m p,rfl⟩⟩).trans_eq sum_comm).trans
  ((sum_le_sum (g := fun l=>2*(2*r:ℝ)^l*P) fun l j => ?_).trans ?_)
 · have e:=(mem_Icc.1 j).2
   have u:(N:ℝ)^l≠0:=(pow_pos (Nat.cast_pos.2 (by nlinarith [show 1≤K by omega])) l).ne'
   simp only[card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero];rw[sum_comm]
   refine(sum_le_sum fun x _=>by
    rw[show(∑d:Fin r→Perm (Fin N), if p3_A d x.1 x.2 then(1:ℝ)else 0) =
     (univ.filter fun d=>p3_A d x.1 x.2).card by rw[card_filter,Nat.cast_sum];simp];norm_cast
    exact p3_Q fun d h=>p3_m ⟨(p3_F.1 h).2.2.2.2,p3_U (p3_F.1 h).2⟩).trans
    ((p3_a3 e (by nlinarith [show 1≤K by
                   omega]) ((by nlinarith:2*(l*K)≤2*(K*K)).trans o) Prod.fst (fun x i =>
                     x.1 (p3_a i)) Prod.snd).trans_eq ?_)
   simp[P];field_simp [u]
 · have A:∀m,∑l∈Icc 1 m,(2*r:ℝ)^l≤2*(2*r:ℝ)^m := fun m=>by
    induction m with
    | zero=>simp
    | succ m ih =>
     rw[show Icc 1 (m+1)=insert (m+1) (Icc 1 m)by
      ext;simp;omega,sum_insert (by simp),pow_succ']
     have h2:(1:ℝ)≤r:=Nat.one_le_cast.2 (by omega)
     nlinarith [p3_R (by linarith:(2 : ℝ)≤2*r) (pow_nonneg (by linarith:(0 : ℝ)≤2*r) m)]
   simp_rw[mul_assoc,←mul_sum,←sum_mul];nlinarith [A K,p3_C (Fintype.card (Fin r →Perm (Fin N)))]
open scoped Classical in
private lemma p3_b6 {r k : ℕ} (hr : 32 ≤ r) (hk : 1 ≤ k) :
 let N:=(2*r)^(2*(4*k))
 ((univ.filter fun e:Fin r→Perm (Fin N)=>¬p3_N e (2*k)).card:ℝ) ≤
  (1/8:ℝ)*Fintype.card (Fin r→Perm (Fin N)):=by
 intro N; let K:=2*k;rcases p3_a2 hr hk with⟨a3,T⟩
 have O:(0:ℝ)<N:=Nat.cast_pos.2 (by dsimp only[N];nlinarith)
 let o:∀{l s},(Fin l→Fin N)×(Fin l→Bool×Fin r)×Fin l×Fin l×(Fin (s-1) →Fin N)×(Fin s→Bool×Fin r)→ℕ→
  Fin (l+s)→Fin N := fun{l s} x d i => if h:i.1 <l then x.1 (p3_c ⟨i.1,h⟩ d)else
   let t:=i.1-l+d
   if t=0 then x.1 x.2.2.1 else if g:t-1<s-1 then x.2.2.2.2.1 ⟨t-1,g⟩
   else x.1 x.2.2.2.1
 let w:∀{l s},(Fin l→Fin N)×(Fin l→Bool×Fin r)×Fin l×Fin l×(Fin (s-1) →Fin N)×(Fin s→Bool×Fin r)→Fin
  (l+s)→Bool×Fin r :=
  fun{l _} x i => if h:i.1<l then x.2.1 ⟨i.1,h⟩else x.2.2.2.2.2 ⟨i.1-l, by omega⟩
 let bi:∀{l s},(Fin r→Perm (Fin N))→_→Prop := fun{l s} e x=>(∀i:Fin (l+s),permStep e (o x 0 i) (w x
  i)=o x 1 i)∧Injective fun i=>p3_d e (o x 0 i) (w x i)
 have L:∀(e:Fin r→Perm (Fin N)) {A B},A∈p3_g e K→B∈p3_g e K→¬B⊆A →¬Disjoint (p3_k e A) (p3_k e B) →
  ∃l∈Icc 1 K,∃s∈Icc 1 K,∃x,bi (l:=l) (s:=s) e x:=by
  intro e A B h1 h2 a9 G;rcases(p3_F.1 h1).2 with⟨H,b2,v1,w1,p,rfl⟩
  rcases(p3_F.1 h2).2 with⟨Y,T,W,w2,v,rfl⟩;rcases not_disjoint_iff.1 G with⟨_,a2,a1⟩
  rw[p3_K p]at a2;rw[p3_K v]at a1;rcases mem_image.1 a1 with⟨E,_,rfl⟩
  rcases not_subset.1 a9 with⟨_,a4,he1⟩;rcases mem_image.1 a4 with⟨U,_,rfl⟩
  have Q:∃d,p3_d e (W (p3_c E d)) (w2 (p3_c E d))∉p3_t e v1 w1 :=
   ⟨U.1+Y-E.1, by rwa[show p3_c E (U.1+Y-E.1)=U from Fin.ext (by
    simp[p3_c, show E.1+(U.1+Y-E.1)=U.1+Y by omega,p3_O U.2])]⟩
  let J:=Nat.find Q; let q:=p3_c E J
  have I:W q∈univ.image v1:=by
   by_cases h0:J=0; · simpa[q,h0,p3_l]using a2
   rw[←p3_K p];refine mem_biUnion.2 ⟨_,not_not.1 (Nat.find_min Q (show J-1<J by omega)), ?_⟩
   have u:=v.2.2.2 (p3_c E (J-1));rw[←p3_B, show J-1+1=J by omega]at u
   rcases hw:w2 (p3_c E (J-1))with⟨_|_,_⟩<;>(rw[hw]at u;simp[p3_d,permStep,←u,q])
  have S:∃s,1≤s∧s≤Y∧W (p3_c q s)∈univ.image v1 :=⟨Y,v.1,le_rfl, by simpa[p3_c,p3_O q.2]using I⟩
  let s:=Nat.find S;rcases Nat.find_spec S with⟨a8,b1,a0⟩
  rcases mem_image.1 I with⟨a,_,b0⟩;rcases mem_image.1 a0 with⟨b,_,a7⟩
  let x:=(v1,w1,a,b,(fun t:Fin (s-1)=>W (p3_c q (t.1+1))), fun t:Fin s =>
    w2 (p3_c q t.1))
  have V:∀i:Fin (H+s),¬i.1<H→∀d≤1,o x d i=W (p3_c q (i.1-H+d)) :=fun i P d hd=>by
    dsimp only[o,x];rw[dif_neg P]; set t:=i.1-H+d
    by_cases h0:t=0; · simp[h0,b0,p3_l]
    by_cases u:t=s; · rw[if_neg h0,dif_neg (by omega),u];exact a7
    simp[h0, show t-1<s-1 by omega, show t-1+1=t by omega]
  have ho:∀t<s,p3_d e (W (p3_c q t)) (w2 (p3_c q t))∉p3_t e v1 w1 := fun t ht =>
   if h0:t=0 then by simpa[h0,p3_l]using Nat.find_spec Q
   else fun hm=>Nat.find_min S ht ⟨by omega, by omega,p3_K p▸mem_biUnion.2
    ⟨_,hm, by rcases w2 (p3_c q t)with⟨_|_,_⟩<;>simp[p3_d]⟩⟩
  refine⟨H,mem_Icc.2 ⟨p.1,b2⟩,s,mem_Icc.2 ⟨a8,b1.trans T⟩,x, fun i => ?_, fun j1 Z eq => ?_⟩
  · by_cases P:i.1<H
    · simp[o,w,x,P,p3_l,p3_B,p.2.2.2 ⟨i.1,P⟩]
    · rw[V i P 0 (by omega),V i P 1 (by omega),p3_B];simp[w,x,P,v.2.2.2]
  · change p3_d e (o x 0 j1) (w x j1)=p3_d e (o x 0 Z) (w x Z)at eq
    by_cases c1:j1.1<H<;>by_cases c2:Z.1<H
    · simp only[o,w,x,c1,c2, ↓reduceDIte,p3_l]at eq
      exact Fin.ext (congrArg (fun z:Fin H=>z.1) (p3_U p eq))
    · rw[V Z c2 0 (by omega)]at eq;simp only[o,w,x,c1,c2, ↓reduceDIte,p3_l,Nat.add_zero]at eq
      exact(ho _ (by omega) (mem_image.2 ⟨_,mem_univ _,eq⟩)).elim
    · rw[V j1 c1 0 (by omega)]at eq;simp only[o,w,x,c1,c2, ↓reduceDIte,p3_l,Nat.add_zero]at eq
      exact(ho _ (by omega) (mem_image.2 ⟨_,mem_univ _,eq.symm⟩)).elim
    · rw[V j1 c1 0 (by omega),V Z c2 0 (by omega)]at eq
      simp only[w,x,c1,c2, ↓reduceDIte,Nat.add_zero]at eq
      have:=p3_L q (by omega) (by omega) (p3_U v eq);exact Fin.ext (by omega)
 refine((show _≤∑l∈Icc 1 K,∑s∈Icc 1 K,∑x,((univ.filter fun e =>
  bi (l:=l) (s:=s) e x).card:ℝ)by
  norm_cast;refine(p3_Q fun e j => ?_).trans (card_biUnion_le.trans (sum_le_sum fun _ _ =>
    card_biUnion_le.trans (sum_le_sum fun _ _=>card_biUnion_le)))
  have h:=(p3_F.1 j).2;dsimp only[p3_N]at h;push Not at h;rcases h with⟨A,h1,B,h2,a6,G⟩
  rcases(if u:B⊆A then L e h2 h1 (fun g=>a6 (Subset.antisymm g u)) fun d =>
    G d.symm else L e h1 h2 u G)with⟨l,hl,s,u,x,hx⟩
  exact mem_biUnion.2 ⟨l,hl,mem_biUnion.2 ⟨s,u,mem_biUnion.2 ⟨x,mem_univ _,p3_m hx⟩⟩⟩).trans
  (sum_le_sum fun l hl=>sum_le_sum (g := fun _=>2*(K:ℝ)^2*(2*r:ℝ)^(2*K)/N *Fintype.card (Fin r→Perm
   (Fin N))) fun s u => ?_)).trans ?_
 · rcases mem_Icc.1 hl with⟨_,a5⟩;rcases mem_Icc.1 u with⟨_,hsK⟩
   refine(p3_a3 (K:=2*K) (by omega) (by dsimp only[K,N];nlinarith)
    ((show 2*((l+s)*(2*K))≤2*(4*k * (4*k))by simpa[K, show 2*(2*k)=4*k by
                                                               omega]using Nat.mul_le_mul_left 2
                                                                (Nat.mul_le_mul_right (4 *
                                                                 k) (show l+s≤4*k by
                                                            omega))).trans T)
    (fun x=>o x 0) (fun x=>o x 1) w).trans (p3_R ?_ (p3_C _))
   have ep:(N:ℝ)^(l+s)=(N:ℝ)^l*(N:ℝ)^(s-1)*N:=by
    rw[←pow_add,←pow_succ, show l+(s-1)+1=l+s by omega]
   rw[ep];simp only[Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
   refine((by rw[pow_add (2*r:ℝ)];field_simp [O.ne'] :
    _=2*((l:ℝ)^2*(2*r:ℝ)^(l+s))/N)).trans_le ?_
   rw[mul_assoc];exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul (p3_G (p3_C
    _) (Nat.cast_le.2 a5) 2)
    (pow_le_pow_right₀ (by exact_mod_cast (show 1≤2*r by omega) : (1 : ℝ)≤2*r) (by omega))
    (pow_nonneg (by linarith [p3_C r]) _) (sq_nonneg _)) (by norm_num)) O.le
 · simp only[sum_const,Nat.card_Icc, show K+1-1=K by omega,nsmul_eq_mul]
   have hr':16*(K:ℝ)^4*(2*r:ℝ)^(2*K)≤N:=by
    exact_mod_cast show 16*K^4*(2*r)^(2*K)≤N by
     rw[show 2*K=4*k by omega]
     refine(Nat.mul_le_mul_right _ (((show 16*K^4≤(4*k)^4 by
      dsimp only[K];nlinarith).trans
      (p3_W a3 4)).trans ?_)).trans_eq (by dsimp only[N];rw[←pow_add];exact congrArg ((2 *
                                            r) ^ ·) (show 4*k+4*k=2*(4*k)by omega))
     rw[←pow_mul,mul_comm];exact p3_W (by omega) _
   refine(by ring:_=2*(K:ℝ)^4*(2*r:ℝ)^(2 *
               K)/N*_).trans_le (p3_R ((div_le_iff₀ O).2 (by linarith)) (p3_C _))
open scoped Classical in
private lemma p3_b7 {r k : ℕ} (q : 32 ≤ r) (w : 1 ≤ k) (B : ∀ j : Fin r → Perm (Fin ((2 * r) ^ (2 *
 (4 * k)))), trace (permHashimotoMatrix j ^ (2 * (4 * (4 * k)))) = (2 * (r : ℝ) - 2) * ((2 *
  r) ^ (2 * (4 * k)) : ℕ) + trace (aeval (permAdjMatrix j) (sphericalChebT (2 * r - 1) (2 * (4 *
   (4 * k)))))) :
 let m:=4*k; let N:=(2*r)^(2*m)
 ∃o:Fin r→Perm (Fin N),p3_z o (4*m)≤30*(8*m:ℝ)^4*(2*r:ℝ)^(6*m) ∧
  (p3_g o (2*k)).card≤32*(2*r)^(2*k)∧p3_N o (2*k):=by
 intro m N; set d:ℝ:=2*r; let P:ℝ:=Fintype.card (Fin r→Perm (Fin N))
 have v:1≤N:=Nat.one_le_pow _ _ (by omega)
 have p:0<d:=by dsimp only[d];exact_mod_cast (show 0<2*r by omega)
 let A:ℝ:=30*(8*m:ℝ)^4*d^(6*m)
 have mk:∀(f:(Fin r→Perm (Fin N))→ℝ) {t c:ℝ},0<t→(∀j,0≤f j)→∑j,f j≤c*t *P→((univ.filter fun j=>t<f
  j).card:ℝ)≤c*P :=
  fun f {t _} z h0 hs=>le_of_mul_le_mul_right ((show _*t≤∑j∈univ.filter (t<f ·),f j by
   rw[←nsmul_eq_mul,←sum_const];exact sum_le_sum fun _ h=>(p3_F.1 h).2.le).trans
   ((sum_le_univ_sum_of_nonneg h0).trans (hs.trans_eq (by ring)))) z
 have h1:=mk (fun j=>p3_z j (4*m)) (t:=A) (c:=1/2)
  (mul_pos (mul_pos (by norm_num) (pow_pos (by exact_mod_cast (show 0<8*m by
                                                omega)) 4)) (pow_pos p _))
  (fun j => let⟨_,_,e⟩:=p3_a0 (by omega) v j (4*m);e▸sum_nonneg (fun _ _=>by
   dsimp only[p3_r];split_ifs;exacts[pow_nonneg (div_nonneg (add_nonneg (abs_nonneg _)
    (sqrt_nonneg _)) zero_le_two) _,le_rfl])) (by
   refine(sum_le_sum (g := fun j=>trace (permHashimotoMatrix j^(8*m))-(d-1)^(8*m) +2*d^(6*m)) fun j
    _ => ?_).trans ?_
   · have G:=p3_b3 (M:=4*m) (by omega) j (B j)
     have s2:(N:ℝ)*(d-1)^(4*m)≤d^(6*m):=by
      rw[show(N:ℝ)=d^(2*m)by simp[N,d], show 6*m=2*m+4*m by omega,pow_add]
      exact mul_le_mul_of_nonneg_left (p3_G (by linarith [show(32:ℝ)≤r by
                                                 exact_mod_cast q]) (by linarith) _) (pow_nonneg
                                                  p.le _)
     rw[show 2*(4*m)=8*m by omega]at G;linarith
   · rw[sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
     have E:64≤d:=by dsimp only[d];exact_mod_cast (show 64≤2*r by omega)
     have hm:16*(m:ℝ)≤d^m:=by dsimp only[d];exact_mod_cast p3_M q (by omega)
     have H:=p3_R (one_le_pow₀ (n:=4) (by exact_mod_cast (show 1≤8*m by
                                               omega) : (1 : ℝ)≤8*m)) (pow_nonneg p.le (6*m))
     have z:=((show 2*(4*m)=8*m by
      omega)▸p3_8 (r:=r) (M:=4*m) (N :=N) (by omega) (by omega) ((by omega:4*(4 *m)=16 *
                                        m)▸(p3_M q (by omega)).trans (Nat.pow_le_pow_right (by
                                         omega) (by omega)))).trans (p3_R (c:=P) (b:=13*(8 *
                                          (m:ℝ))^4*d^(6*m)) (by
        rw[show(N:ℝ)=d^(2*m)by simp[N,d],mul_div_assoc, show 8*m=6*m+2*m by
         omega,pow_add,mul_div_cancel_right₀ _ (pow_pos p _).ne']
        have p1:d^m*d^(4*m)≤d^(6*m) :=
          (pow_add d ..).symm.trans_le (pow_le_pow_right₀ (by linarith) (by omega))
        have p2:2*d≤1/2*d^(6*m) :=
          (by nlinarith:2*d≤1/2*d^2).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
           (by linarith) (by omega)) (by norm_num))
        have:4*(r:ℝ)=2*d:=by dsimp only[d];ring
        push_cast at H ⊢;nlinarith [pow_nonneg p.le (4*m)]) (p3_C _))
     dsimp only[A,P]at *;nlinarith [p3_C (Fintype.card (Fin r→Perm (Fin N)))])
 have h2:=mk (fun j=>(p3_g j (2*k)).card) (t:=32*d^(2*k)) (c:=1 /
  8) (mul_pos (by norm_num) (pow_pos p _)) (fun _=>(p3_C _)) ((p3_b5 q w).trans_eq (by ring))
 rcases exists_mem_notMem_of_card_lt_card (t:=univ) (s:=((univ.filter fun j=>A<p3_z j (4 *m))∪
  univ.filter fun j=>32*d^(2*k)<(p3_g j (2*k)).card)∪univ.filter fun j =>
    ¬p3_N j (2*k)) (Nat.cast_lt (α :=ℝ).1 ((Nat.cast_le.2 ((card_union_le _ _).trans
     (Nat.add_le_add_right (card_union_le _ _)
       _))).trans_lt (by rw[card_univ];push_cast;linarith [p3_b6 q w,
    show 0<P from Nat.cast_pos.2 Fintype.card_pos])))with⟨j,_,u⟩
 simp only[mem_union,not_or,p3_F,mem_univ,true_and,not_lt,not_not]at u
 exact⟨j,u.1.1, by exact_mod_cast (show((p3_g j (2*k)).card:ℝ) ≤
  ((32*(2*r)^(2*k):ℕ):ℝ)by simpa[d]using u.1.2),u.2⟩
open scoped Classical in
private lemma p3_b8 {r N k : ℕ} (o : Fin r →
 Perm (Fin N)) (j : Fin r) (u x : Fin N) (a6 : x ≠ o j x) (a5 : x ∉ p3_o ((fun z =>
   univ.image (permStep o z))) {u, o j u} (2 * k)) (b0 : o j x ∉ p3_o ((fun z =>
     univ.image (permStep o z))) {u, o j u} (2 * k)) (a9 : ∀ E ∈ p3_g o (2 * k), x ∉ p3_k o E) :
 let A:=update o j (swap (o j u) (o j x)*o j)
 (∀z∉({u,o j u,x,o j x}:Finset (Fin N)),∀p,permStep A z p=permStep o z p) ∧
 (∀E∈p3_g A (2*k),E∈p3_g o (2*k)∧(j,u)∉E):=by
 intro A; let v:=o j u; let y:=o j x
 have a7:u≠x := fun e=>a5 (p3_S _ _ (Nat.zero_le _) (e▸mem_insert_self u {v}))
 have a2:A j u=y:=by simp[A,y]
 have a0:A j x=v:=by simp[A,v]
 have a1:∀z,z≠u→z≠x→A j z=o j z := fun z a b=>by
  simp[A,swap_apply_of_ne_of_ne ((o j).injective.ne a) ((o j).injective.ne b)]
 have a3:∀z,z≠v→z≠y→(A j).symm z=(o j).symm z := fun z a b =>
   (A j).symm_apply_eq.2 (by rw[a1 _ (fun e=>a (by simp[←e,v]))
   (fun e=>b (by simp[←e,y])),apply_symm_apply])
 let J:Fin N→Bool×Fin r→Prop := fun z p=>p3_d A z p≠(j,u)∧p3_d A z p≠(j,x)
 have I:∀{z p},J z p → permStep o z p=permStep A z p∧p3_d o z p=p3_d A z p:=by
  rintro z ⟨b,j'⟩ ⟨H,h2⟩;by_cases hj:j'=j;swap; · cases b<;>simp[permStep,p3_d,A,hj]
  subst hj;cases b
  · exact⟨(a1 z (fun e=>H (by simp[p3_d,e])) (fun e=>h2 (by simp[p3_d,e]))).symm,rfl⟩
  · have s:=a3 z (fun e=>h2 (by simp[p3_d,e,←a0])) (fun e=>H (by simp[p3_d,e,←a2]))
    exact⟨s.symm, by simp[p3_d,s]⟩
 refine⟨fun z U ⟨b,j'⟩=>by
  simp only[mem_insert,mem_singleton,not_or]at U;by_cases hj:j'=j
  · subst hj;cases b<;>[exact a1 z U.1 U.2.2.1;exact a3 z U.2.1 U.2.2.2]
  · cases b<;>simp[permStep,A,hj], fun E hE => ?_⟩
 rcases(p3_F.1 hE).2 with⟨l,a8,f,w,O,rfl⟩
 have T (i:Fin l) (m) (hm:m≤2*k) (ha:∀t<m,J (f (p3_c (p3_a i) t)) (w (p3_c (p3_a i) t))) (he:(f
  (p3_a i)∈({u,v}:Finset _) ∧f (p3_c (p3_a i) m)∈({x,y}:Finset _)) ∨
   (f (p3_a i)∈({x,y}:Finset _)∧f (p3_c (p3_a i) m)∈({u,v}:Finset _))):False:=by
  have go (g:ℕ→Fin N) (h0:g 0∈({u,v}:Finset _)) (hg:∀t<m,∃p,permStep o (g t) p =g (t+1)) :∀t≤m,g t∈
   p3_o (fun z=>univ.image (permStep o z)) {u,v} t := fun t=>by
   induction t with
   | zero=>exact fun _=>h0
   | succ t ih=>exact fun _ => let⟨p,hp⟩:=hg t (by omega)
    mem_union_right _ (mem_biUnion.2 ⟨g t,ih (by omega),mem_image.2 ⟨p,mem_univ _,hp⟩⟩)
  have dj {z} (U:z∈({x,y}:Finset _)):z∉p3_o (fun z=>univ.image (permStep o z)) {u,v} (2*k):=by
   rcases mem_insert.1 U with rfl|U;exacts[a5,mem_singleton.1 U▸b0]
  have st (t) (L:t<m):∃p,permStep o (f (p3_c (p3_a i) t)) p=f (p3_c (p3_a i) (t+1)) :=
   ⟨_, by rw[(I (ha t L)).1,O.2.2.2,←p3_B]⟩
  refine he.elim (fun⟨a,b⟩=>dj b (p3_S _ _ hm (go _ (by rwa[p3_l]) st m le_rfl))) fun⟨b,a⟩ =>
    dj b (p3_S _ _ hm ?_)
  simpa[p3_l]using go (fun t=>f (p3_c (p3_a i) (m-t))) (by simpa using a) (fun t L =>
   let⟨p,hp⟩:=st (m-(t+1)) (by omega)
   ⟨p3_e p,(p3_E ..).1 (by rwa[show m-(t+1)+1=m-t by omega]at hp)⟩) m le_rfl
 have a4:∀(B i2:Fin l) (b:Bool),B≠i2→(∀i,i≠B→i≠i2→J (f i) (w i)) →
  f (p3_a B)=(if b then x else y) → f i2=(if b then y else x)→False:=by
  intro B i2 b P Z f1 V;rcases p3_Z P with⟨d,_,_,G,hn⟩
  have oh:∀t<d-1,J (f (p3_c (p3_a B) t)) (w (p3_c (p3_a B) t)) := fun t L =>
    Z _ (hn t L).1 (hn t L).2
  have hd2:2≤d:=by_contra fun h=>by
   have ef:f (p3_a B)=f i2:=by rw[←G, show d-1=0 by omega,p3_l]
   rw[f1,V]at ef;cases b<;>exact a6 (by simpa[y,eq_comm]using ef)
  let g:Fin d→Fin N := fun t=>f (p3_c (p3_a B) t.1)
  let q:Fin d→Bool×Fin r := fun t => if t.1+1<d then w (p3_c (p3_a B) t.1)else(b,j)
  have hc:p3_A o g q:=⟨by omega, fun a c e=>Fin.ext (p3_L _ (by omega) (by omega) (O.2.1 e)),(p3_w
   q).2 fun t=>by
    by_cases H:t.1+1<d
    · have en:(p3_a t).1=t.1+1:=by simp[p3_a,p3_O H]
      by_cases h2:t.1+2<d
      · simp only[q,H,en, show t.1+1 + 1<d by omega, ↓reduceIte,p3_B]
        exact(p3_w w).1 O.2.2.1 _
      · simp only[q,H,en, show ¬t.1+1 + 1<d by omega, ↓reduceIte];intro he
        have hw:w (p3_c (p3_a B) t.1)=(!b,j):=by rw[←p3_n (w _),←he];rfl
        have Y:=(I (oh t.1 (by omega))).1.trans (O.2.2.2 _)
        rw[hw,←p3_B, show t.1+1=d-1 by omega,G,V]at Y
        refine(oh t.1 (by omega)).2 ((I (oh t.1 (by omega))).2 ▸ ?_);rw[hw]
        cases b<;>simp only[Bool.not_false,Bool.not_true,permStep, ↓reduceIte,
         Bool.false_eq_true]at Y;exacts[by simp[p3_d,Y], by simp[p3_d,(o j).injective Y]]
    · simp only[q,H, show(p3_a t).1=0 by simp[p3_a, show t.1+1=d by omega],
       show 0+1<d by omega, ↓reduceIte];intro he
      exact(oh 0 (by omega)).2 ((I (oh 0 (by omega))).2 ▸ by
       rw[show w (p3_c (p3_a B) 0)=(!b,j)by simpa[p3_e]using he,p3_l,f1]
       cases b<;>simp[p3_d,y]),
   fun t=>by
    by_cases H:t.1+1<d
    · simp only[g,q,if_pos H, show(p3_a t).1=t.1+1 by
       simp[p3_a,p3_O H],(I (oh t.1 (by omega))).1,O.2.2.2,p3_B]
    · simp only[g,q,if_neg H, show(p3_a t).1=0 by simp[p3_a,
       show t.1+1=d by omega], show t.1=d-1 by omega,G,p3_l,f1,V]
      cases b<;>simp[permStep,y]⟩
  exact a9 _ (p3_m ⟨d, by omega,g,q,hc,rfl⟩) (p3_K hc ▸
   mem_image.2 (by cases b<;>[exact⟨⟨d-1, by omega⟩,mem_univ _, by simp[g,G,V]⟩;
    exact⟨⟨0, by omega⟩,mem_univ _, by simp[g,p3_l,f1]⟩]))
 have Q:∀{a b},A j a=b→∀i:Fin l,p3_d A (f i) (w i)=(j,a) →(f i=a∧f (p3_a i)=b)∨(f i=b∧f (p3_a i)=a)
  := fun{a b} hab i S=>by
  have Y:=O.2.2.2 i;rcases hw:w i with⟨_|_,_⟩<;>rw[hw]at S Y <;>
   cases congrArg Prod.fst S
  · have e:f i=a:=congrArg Prod.snd S;exact Or.inl ⟨e,Y.symm.trans (e▸hab)⟩
  · have e:f i=b:=by
     rw[←hab,← show(A j).symm (f i)=a from congrArg Prod.snd S,apply_symm_apply]
    exact Or.inr ⟨e,Y.symm.trans (e▸(A j).symm_apply_eq.2 hab.symm)⟩
 have W:∀(i:Fin l),(∀t≠i,J (f t) (w t))→∀{a b},A j a=b → p3_d A (f i) (w i)=(j,a)→(a∈({u,v}:Finset
  _)∧b∈({x,y}:Finset _) ∨a∈({x,y}:Finset _)∧b∈({u,v}:Finset _))→False := fun i Z {a b} hab S hm=>by
  have:=O.1
  have e0:p3_c (p3_a i) (l-1)=i:=Fin.ext (by
   simp[p3_c,p3_a, show i.1+1 + (l-1)=i.1+l by omega,p3_O i.2])
  refine T i (l-1) (by omega) (fun t L=>Z _ fun e=>by
   have:=p3_L (p3_a i) (by omega) (by omega) (e.trans e0.symm);omega) (by
   rw[e0];rcases Q hab i S with⟨e1,e2⟩|⟨e1,e2⟩<;>(rw[e1,e2];tauto))
 have S:=p3_U O
 have nm:∀{a},(j,a)∉p3_t A f w→∀i,p3_d A (f i) (w i)≠(j,a) := fun h i e =>
   h (e▸mem_image_of_mem _ (mem_univ i))
 by_cases c1:(j,u)∈p3_t A f w<;>by_cases c2:(j,x)∈p3_t A f w
 · exfalso;rcases mem_image.1 c1 with⟨B,_,H⟩;rcases mem_image.1 c2 with⟨i2,_,h2⟩
   have P:B≠i2 := fun e=>a7 (Prod.mk.inj (H.symm.trans (e▸h2))).2
   have Z:∀i,i≠B→i≠i2→J (f i) (w i) := fun i a b=>⟨fun e=>a (S (e.trans H.symm)),fun e=>b (S
    (e.trans h2.symm))⟩
   rcases p3_Z P with⟨d,_,_,G,hn⟩
   rcases Q a2 B H with⟨f1,g1⟩|⟨f1,g1⟩<;>rcases Q a0 i2 h2 with⟨V,g2⟩|⟨V,g2⟩
   exacts[a4 B i2 false P Z g1 V,T B (d-1) (by omega) (fun t L =>
     Z _ (hn t L).1 (hn t L).2) (by simp[g1,G,V]),T B (d-1) (by omega) (fun t L =>
       Z _ (hn t L).1 (hn t L).2) (by simp[g1,G,V]),a4 i2 B true P.symm (fun i a b =>
         Z i b a) g2 f1]
 · rcases mem_image.1 c1 with⟨i,_,h⟩
   exact(W i (fun t n=>⟨fun e=>n (S (e.trans h.symm)),nm c2 t⟩) a2 h (by simp)).elim
 · rcases mem_image.1 c2 with⟨i,_,h⟩
   exact(W i (fun t n=>⟨nm c1 t, fun e=>n (S (e.trans h.symm))⟩) a0 h (by simp)).elim
 · exact⟨p3_m ⟨l,a8,f,w,⟨O.1,O.2.1,O.2.2.1, fun i=>(I ⟨nm c1 i,nm c2 i⟩).1.trans (O.2.2.2 i)⟩,
    image_congr fun i _=>(I ⟨nm c1 i,nm c2 i⟩).2.symm⟩,c1⟩
open scoped Classical in
private lemma p3_b9 {r k : ℕ} (hr : 32 ≤ r) (hk : 1 ≤ k) (o : Fin r → Perm (Fin ((2 * r) ^ (2 * (4 *
 k))))) (Q : (p3_g o (2 * k)).card ≤ 32 * (2 * r) ^ (2 * k)) (V : p3_N o (2 * k)) : ∃ G : Fin r →
  Perm (Fin ((2 * r) ^ (2 * (4 * k)))), p3_g G (2 * k) = ∅ ∧
  ∀ z, (univ.filter fun p => permStep G z p ≠ permStep o z p).card ≤ 2 := by
 let D:=2*r; let N:=D^(2*(4*k)); let w:=p3_g o (2*k)
 have go:∀c (d:Fin r→Perm (Fin N)) (T:Finset (Fin N)),(p3_g d (2*k)).card≤c → p3_g d (2*k)⊆w→(∀E∈
  p3_g d (2*k),∀e∈E,d e.1 e.2=o e.1 e.2)→(∀E∈p3_g d (2 *k),Disjoint T (p3_k o E))→T.card≤4*
  (w.card-(p3_g d (2*k)).card)→(∀z∉T,∀p,permStep d z p=permStep o z p)→(∀z,(univ.filter fun p =>
      permStep d z p≠permStep o z p).card≤2)→∃G,p3_g G (2*k) = ∅ ∧
   ∀z,(univ.filter fun p=>permStep G z p≠permStep o z p).card≤2:=by
  intro c;induction c with
  | zero=>intro d _ hc _ _ _ _ _ h2;exact⟨d,card_eq_zero.1 (by omega),h2⟩
  | succ c ih =>
   intro d T hc L a2 a1 hTc h0 h2; set R:=p3_g d (2*k);by_cases hR:R = ∅; · exact⟨d,hR,h2⟩
   rcases nonempty_iff_ne_empty.2 hR with⟨E,J⟩
   obtain⟨⟨j,u⟩,hju⟩:E.Nonempty:=by
    rcases(p3_F.1 J).2 with⟨_,_,_,_,hb,rfl⟩;exact⟨_,mem_image_of_mem _ (mem_univ ⟨0,hb.1⟩)⟩
   have P:∀A∈R,p3_k d A=p3_k o A := fun A H =>
    biUnion_congr rfl fun e he=>by rw[a2 A H e he]
   let v:=d j u; let W:=R.biUnion (p3_k d); let B:=p3_o ((fun z =>
     univ.image (permStep d z))) {u,v} (2*k)
   let M:=T∪W ∪ B
   have hF:(M∪M.image (d j).symm).card<N:=by
    have hW:W.card≤64*k * D^(2*k):=(card_biUnion_le.trans (sum_le_sum (g := fun _=>2*k) fun A H=>by
      rcases(p3_F.1 H).2 with⟨_,hl,_,_,hb,rfl⟩
      rw[p3_K hb];exact card_image_le.trans (by simp[hl]))).trans
     (by simp only[sum_const,smul_eq_mul]
         have:=Nat.mul_le_mul_right (2*k) ((p3_Q L).trans Q);dsimp only[D]at *;linarith)
    have hB:B.card≤2*(2*D)^(2*k):=(p3_X (D:=D) (fun _ =>
      card_image_le.trans (by simp[D])) _ _).trans (Nat.mul_le_mul ((card_insert_le u {v}).trans
       (by simp)) (p3_W (by omega) _))
    have hD:64≤D:=by omega
    have pw:∀{a b},a≤b→D^a≤D^b:=Nat.pow_le_pow_right (by omega)
    have h1:128*D^(2*k)≤D^(4*k):=(Nat.mul_le_mul_right _
     (show 128≤D^2 by nlinarith)).trans ((pow_add ..).symm.trans_le (pw (by omega)))
    have h3:64*k * D^(2*k)≤D^(4*k) :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) ((p3_P k).trans (p3_W (b :=
        D) (by omega) k)))).trans (by rw[←pow_succ',←pow_add];exact pw (by omega))
    have h4:2*(2*D)^(2*k)≤D^(4*k):=by
     rw[mul_pow,pow_mul 2 2 k,←mul_assoc]
     exact(Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 2≤D by
      omega) (p3_W (b:=D) (by omega) k))).trans (by
       rw[←pow_succ',←pow_add];exact pw (by omega))
    have h5:6*D^(4*k)<N:=(Nat.mul_lt_mul_of_pos_right (show 6<D by
     omega) (Nat.one_le_pow _ _ (by omega))).trans_le ((pow_succ' D _).symm.trans_le (pw (by
      omega)))
    have:=(card_union_le M (M.image (d j).symm)).trans (Nat.add_le_add_left card_image_le M.card)
    have:=(card_union_le (T∪W) B).trans (Nat.add_le_add_right (card_union_le T W) B.card)
    have:w.card-R.card≤32*D^(2*k):=(Nat.sub_le w.card R.card).trans Q;linarith
   rcases p3_Y hF with⟨x,a0⟩; let y:=d j x; have Y:x∉M := fun m=>a0 (mem_union_left _ m)
   have hy:y∉M := fun m=>a0 (mem_union_right _ (mem_image.2 ⟨y,m, by simp[y]⟩))
   simp only[M,mem_union,not_or]at Y hy
   have a4:x≠y := fun e=>Y.1.2 (mem_biUnion.2 ⟨_,p3_m ⟨1, by
    omega, fun _=>x, fun _=>(false,j),⟨le_rfl, fun _ _ _=>Subsingleton.elim _ _,fun _ _ _=>by simp,
     fun _=>e.symm⟩,rfl⟩,
    mem_biUnion.2 ⟨(j,x),mem_image_of_mem _ (mem_univ 0), by simp⟩⟩)
   let q:=update d j (swap v y*d j)
   rcases p3_b8 d j u x a4 Y.2 hy.2 (fun A H m=>Y.1.2 (mem_biUnion.2 ⟨A,H,m⟩))with⟨ho,U⟩
   have I:p3_g q (2*k)⊆R.erase E := fun A H=>mem_erase.2 ⟨fun e=>(U A H).2 (e▸hju),(U A H).1⟩
   have O:∀{z},z=u∨z=v→z∈p3_k d E := fun h =>
    mem_biUnion.2 ⟨(j,u),hju, by rcases h with rfl|rfl<;>simp[v]⟩
   let S:Finset (Fin N):={u,v,x,y}
   have a3:∀A∈R.erase E,Disjoint S (p3_k d A) := fun A H=>disjoint_left.2 fun z Z hm=>by
     have mA:=mem_of_mem_erase H
     have hd:Disjoint (p3_k d E) (p3_k d A):=by
      rw[P E J,P A mA];exact V _ (L J) _ (L mA) (ne_of_mem_erase H).symm
     simp only[S,mem_insert,mem_singleton]at Z;rcases Z with rfl|rfl|rfl|rfl
     exacts[disjoint_left.1 hd (O (Or.inl rfl)) hm,disjoint_left.1 hd (O (Or.inr rfl)) hm,Y.1.2
      (mem_biUnion.2 ⟨A,mA,hm⟩),hy.1.2 (mem_biUnion.2 ⟨A,mA,hm⟩)]
   refine ih q (T∪S) (Nat.le_of_lt_succ ((p3_Q I).trans_lt ((card_erase_lt_of_mem J).trans_le hc)))
    ((I.trans (erase_subset _ _)).trans L) (fun A H ⟨j',z⟩ he => ?_) (fun A H =>
      disjoint_union_left.2 ⟨a1 A (mem_of_mem_erase (I H)),
       P A (mem_of_mem_erase (I H))▸a3 A (I H)⟩) ((card_union_le T S).trans (by
     have:S.card≤4 :=(card_insert_le _ _).trans (add_le_add_left ((card_insert_le _ _).trans
      (add_le_add_left (card_insert_le _ _) 1)) 1)
     have:=(p3_Q I).trans_lt (card_erase_lt_of_mem J); have:=p3_Q L;omega))
    (fun z Z p=>by simp only[mem_union,not_or]at Z;exact(ho z Z.2 p).trans (h0 z Z.1 p))
    fun z => ?_
   · rw[←a2 A (mem_of_mem_erase (I H)) (j',z) he];by_cases hj:j'=j;swap; · simp[q,hj]
     subst j'; have dA:=disjoint_left.1 (a3 A (I H))
     have m2:d j z∈p3_k d A:=mem_biUnion.2 ⟨(j,z),he, by simp⟩
     dsimp only[q];rw[update_self,Perm.mul_apply,swap_apply_of_ne_of_ne (fun e=>dA (by
      rw[e];simp[S]) m2) (fun e=>dA (by rw[e];simp[S]) m2)]
   · by_cases hS:z∈S;swap
     · simpa only [show ∀p,permStep q z p=permStep d z p from ho z hS]using h2 z
     have hT:z∉T := fun m=>by
      have dE:=disjoint_left.1 (a1 E J) m;rw[←P E J]at dE
      simp only[S,mem_insert,mem_singleton]at hS;rcases hS with rfl|rfl|rfl|rfl
      exacts[dE (O (Or.inl rfl)),dE (O (Or.inr rfl)),Y.1.1 m,hy.1.1 m]
     exact(p3_Q (t:={(false,j),(true,j)}) fun⟨b,j'⟩ hp=>by
      have ne:=h0 z hT (b,j')▸(p3_F.1 hp).2
      obtain rfl:j'=j:=by_contra fun g=>ne (by cases b<;>simp[permStep,q,g])
      cases b<;>simp).trans (card_insert_le _ _)
 exact go w.card o ∅ le_rfl Subset.rfl (fun _ _ _ _=>rfl) (fun _ _ =>
   disjoint_empty_left _) (by simp) (fun _ _ _=>rfl) (by simp)
private lemma p3_c0 {r N : ℕ} {j o : Fin r → Perm (Fin N)} (B : ∀ z,
 (univ.filter fun p : Bool × Fin r => permStep o z p ≠ permStep j z p).card ≤
  2) {q : ℝ} (u : ∀ v : Fin N → ℝ, univ.sum v = 0 →
  |∑ x, v x * (permAdjMatrix j).mulVec v x| ≤ q * ∑ x, v x ^ 2)
 (v : Fin N → ℝ) (L : univ.sum v = 0) :
 |∑ x, v x * (permAdjMatrix o).mulVec v x| ≤ (q + 4) * ∑ x, v x ^ 2 := by
 classical
 let C:Fin N→Bool×Fin r→Prop := fun x p=>permStep o x p≠permStep j x p
 have A:∀(d:Fin r→Perm (Fin N)) x,(permAdjMatrix d).mulVec v x =∑p,v (permStep d x p) := fun d x=>by
  rw[mulVec,dotProduct,←sum_fiberwise_of_maps_to (g:=permStep d x) fun _ _=>mem_univ _]
  exact sum_congr rfl fun y _=>by
   rw[sum_congr rfl fun p J=>by rw[(p3_F.1 J).2]];simp[permAdjMatrix]
 have E:∀x,∑p,(if C x p then v x^2 else 0)≤2*v x^2 := fun x=>by
  rw[←sum_filter,sum_const,nsmul_eq_mul];exact p3_R (by exact_mod_cast B x) (sq_nonneg _)
 have w:∀(d:Fin r→Perm (Fin N)),(∀x p,C x p→C (permStep d x p) (p3_e p)) →∑x,∑p,(if C x p then v
  (permStep d x p)^2 else 0)≤2*∑x,v x^2 := fun d I=>by
  let e:Perm (Fin N×(Bool×Fin r)):=⟨fun z=>(permStep d z.1 z.2,p3_e z.2), fun z =>
    (permStep d z.1 z.2,p3_e z.2), fun _=>Prod.ext (p3_v _ _ _) (p3_n _), fun _ =>
      Prod.ext (p3_v _ _ _) (p3_n _)⟩
  rw[←Fintype.sum_prod_type',mul_sum]
  exact((sum_le_sum fun z _ => show _ ≤ if C (e z).1 (e z).2 then v (e z).1^2 else 0 by
   split_ifs with a b;exacts[le_rfl,(b (I _ _ a)).elim,sq_nonneg _,le_rfl]).trans_eq
   (sum_comp e fun z => if C z.1 z.2 then v z.1^2 else 0)).trans
   ((Fintype.sum_prod_type' _).trans_le (sum_le_sum fun x _=>E x))
 have hD : |∑x,v x*(permAdjMatrix o).mulVec v x -
  ∑x,v x*(permAdjMatrix j).mulVec v x| ≤ 4*∑x,v x^2:=by
  rw[←sum_sub_distrib]
  refine(abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun x=>∑p,((if C x p then v x^2 else 0)+
   (if C x p then v (permStep o x p)^2 else 0)/2 +(if C x p then v (permStep j x p)^2 else 0)/2))
   fun x _ => ?_).trans ?_)
  · rw[A,A,←mul_sub,←sum_sub_distrib,mul_sum]
    refine(abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    by_cases h:C x p;swap; · simp[h,not_not.1 h]
    have G:∀a b:ℝ, |a*b| ≤ (a^2+b^2)/2 := fun a b=>by
     rw[abs_mul];nlinarith [sq_nonneg (|a| - |b|),sq_abs a,sq_abs b]
    simp only[if_pos h,mul_sub]
    linarith [abs_sub (v x*v (permStep o x p)) (v x*v (permStep j x p)),G (v x) (v (permStep o x
     p)),G (v x) (v (permStep j x p))]
  · simp only[sum_add_distrib,←sum_div]
    linarith [show ∑x,∑p,(if C x p then v x^2 else 0)≤2*∑x,v x^2 by
     rw[mul_sum];exact sum_le_sum fun x _=>E x,w o fun _ _ h g=>h (by
      rw[p3_v]at g;exact((p3_E ..).2 g.symm).symm),
     w j fun _ _ h g=>h (by rw[p3_v]at g;exact(p3_E ..).2 g)]
 have H:=abs_add_le (∑x,v x*(permAdjMatrix j).mulVec v x) (∑x,v x *(permAdjMatrix o).mulVec v x-∑x,v
  x*(permAdjMatrix j).mulVec v x)
 rw[add_sub_cancel]at H;linarith [u v L]
open scoped Classical in
private lemma p3_a4 (B : ∀ (r N m : ℕ) (d : Fin r → Perm (Fin N)), 1 ≤ r → 1 ≤ m →
 trace (permHashimotoMatrix d ^ (2 * m)) = (2 * (r : ℝ) - 2) * N +
  trace (aeval (permAdjMatrix d) (sphericalChebT (2 * r - 1) (2 * m)))) {r k : ℕ} (P : 32 ≤
   r) (L : 1 ≤ k) : ∃ G : SimpleGraph (Fin ((2 * r) ^ (2 * (4 * k)))), G.IsRegularOfDegree (2 * r) ∧
  (2 * k : ℕ∞) < G.egirth ∧ HasSpectralBound G (3 * (2 * (r : ℝ)) ^ ((3 : ℝ) / 4) + 2) := by
 rcases p3_b7 P L (fun d=>B _ _ _ d (by omega) (by omega))with⟨j,V,H,z⟩
 rcases p3_b9 P L j H z with⟨d,J,O⟩
 have A:∀{l},l≤2*k→∀(f:Fin l→_) w,¬p3_A d f w := fun Q f w h =>
   notMem_empty (p3_t d f w) (J▸p3_m ⟨_,Q,f,w,h,rfl⟩)
 have o:∀u p,permStep d u p≠u := fun u p e=>A (l:=1) (by omega) (fun _=>u) (fun _=>p) ⟨le_rfl, fun _
  _ _=>Subsingleton.elim _ _, fun _ _ _=>by
   rcases p with⟨_|_,_⟩<;>simp, fun _=>e⟩
 have I:∀u {p q},permStep d u p=permStep d u q → p=q := fun u {p q} e =>
  by_contra fun S=>A (l:=2) (by omega) ![u,permStep d u p] ![p,p3_e q] ⟨by omega, by
   intro a b h;fin_cases a<;>fin_cases b <;> first|rfl|exact(o u p h.symm).elim|exact(o u p h).elim,
   (p3_w _).2 fun i=>by
    fin_cases i
    · exact fun h=>S (by simpa[p3_a,p3_n]using congrArg p3_e h.symm)
    · simpa[p3_a,p3_n]using S,
   fun i=>by fin_cases i<;>simp[p3_a,e,p3_v]⟩
 let G:SimpleGraph (Fin ((2*r)^(2*(4*k)))):=⟨fun u v=>∃p,permStep d u p=v,⟨fun _ _ ⟨p,h⟩=>⟨p3_e p,
  (p3_E d _ _ p).1 h⟩⟩,⟨fun _ ⟨p,h⟩=>o _ p h⟩⟩
 refine⟨G, fun u=>by
  rw[←G.card_neighborFinset_eq_degree]
  refine(congrArg card (show _=univ.image (permStep d u)by ext;simp[mem_neighborFinset,G])).trans ?_
  rw[card_image_of_injective _ fun _ _=>I u];simp,
  (show((2*k:ℕ):ℕ∞)<((2*k +1:ℕ):ℕ∞)from Nat.cast_lt.2 (Nat.lt_succ_self _)).trans_le (le_iInf₂ fun _
   w=>le_iInf fun T=>Nat.cast_le.2 (by_contra fun Y=>by
   have Q:w.length≤2*k:=by omega
   have h3:=T.three_le_length; let f:Fin w.length→_ := fun i=>w.getVert (i.1+1)
   have E:Injective f := fun a b e=>Fin.ext (by
    have g:∀i:Fin w.length,f i=w.support.tail[i.1]'(by simp) := fun i=>by
     rw[List.getElem_tail];exact w.getVert_eq_support_getElem (by omega)
    exact T.support_nodup.getElem_inj_iff.1 ((g a).symm.trans (e.trans (g b))))
   choose q hq using fun i:Fin w.length => show G.Adj (f i) (f (p3_a i))by
    dsimp only[f,p3_a];by_cases h:i.1+1<w.length
    · rw[p3_O h];exact w.adj_getVert_succ h
    · rw[show i.1+1=w.length by omega,Nat.mod_self,w.getVert_length]
      simpa using w.adj_getVert_succ (i:=0) (by omega)
   exact A Q f q ⟨by omega,E,(p3_w q).2 fun i eq=>by
    have h:=hq (p3_a i);rw[eq,←hq i,p3_v]at h
    have:=p3_V (k1:=w.length) (a:=i.1) (x:=2) (y :=
      0) (by omega) (by omega) (by simpa[p3_a,Nat.mod_add_mod,add_assoc]using
      (congrArg Fin.val (E h.symm)).trans (p3_O i.2).symm);omega,hq⟩)),
  fun v Z=>by
   rw[show graphAdjMatrix G=permAdjMatrix d by
    ext x y;simp only[graphAdjMatrix,permAdjMatrix];by_cases h:G.Adj x y
    · rcases h with⟨p,U⟩;rw[if_pos ⟨p,U⟩, show univ.filter (fun q=>permStep d x q=y) ={p}by
       ext q;simp[←U, show permStep d x q=permStep d x p↔q=p from⟨I x, fun e =>
         e▸rfl⟩]];simp
    · rw[if_neg h,filter_eq_empty_iff.2 fun p _ e=>h ⟨p,e⟩];simp]
   refine(p3_c0 O (p3_b4 P L j V) v Z).trans (p3_R ?_ (sum_nonneg fun _ _=>sq_nonneg _))
   have W:(64:ℝ)≤2*r:=by exact_mod_cast (show 64≤2*r by omega)
   linarith [p3_a1 (c :=
     4) (by linarith) ((by norm_num:(4 : ℝ)^4≤64^3).trans (p3_G (by norm_num) W 3))]⟩
private lemma p3_c1 {N K : ℕ} {H : SimpleGraph (Fin N)} (G : (K : ℕ∞) <
 H.egirth) {a b : Fin N} (E : (K : ℕ∞) ≤ H.edist a b) :
 (K : ℕ∞) < (H ⊔ fromEdgeSet {s(a, b)}).egirth := by
 classical
 refine(Nat.cast_lt.2 K.lt_succ_self:(K:ℕ∞)<((K+1:ℕ):ℕ∞)).trans_le (le_iInf₂ fun u w =>
   le_iInf fun B=>Nat.cast_le.2 (by_contra fun L => ?_))
 have h:w.length≤K:=by omega
 have o:∀{x y} (p:(H⊔fromEdgeSet {s(a,b)}).Walk x y),s(a,b)∉p.edges →∀e∈p.edges,e∈H.edgeSet := fun p
  I e=>by
  induction e using Sym2.ind with|_ r t =>
  exact fun A=>(p.adj_of_mem_edges A).resolve_right fun g=>I (by
   have c:s(r,t)=s(a,b):=g.1;rwa[c]at A)
 by_cases hm:s(a,b)∈w.edges;swap
 · exact G.not_ge (((iInf₂_le u _).trans (iInf_le _ (B.transfer (o w hm)))).trans (by
    simpa using(Nat.cast_le.2 h:(w.length:ℕ∞)≤K)))
 have j {x y} (p:(H⊔fromEdgeSet {s(a,b)}).Walk x y):∀(q:(H⊔fromEdgeSet {s(a,b)}).Walk y x),
  s(a,b)∈p.edges→(p.edges ++ q.edges).Nodup → p.length+q.length≤K→False:=by
  induction p with
  | nil=>simp
  | @cons x z y c p ih =>
   intro q m d J;simp only[Walk.edges_cons,List.cons_append,List.nodup_cons,List.mem_append,
    List.mem_cons,not_or,Walk.length_cons]at m d J
   refine m.elim (fun e => ?_) fun m=>ih (q.concat c) m (by
    rw[Walk.edges_concat,List.concat_eq_append,←List.append_assoc]
    exact List.nodup_append_comm.1 (List.nodup_cons.2 ⟨by simp[d.1],
     List.nodup_append_comm.1 (by simpa using d.2)⟩))
    (by rw[Walk.length_concat];omega)
   have v:H.edist z x<K :=
     ((edist_le ((p.append q).transfer H (o _ (by simp[Walk.edges_append,e,d.1.1,
                                                   d.1.2])))).trans_eq (by
                                                    rw[Walk.length_transfer])).trans_lt
                                                     (Nat.cast_lt.2 (by
                                                      rw[Walk.length_append];omega))
   rcases Sym2.eq_iff.1 e with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>[rw[SimpleGraph.edist_comm]at v;skip]<;>exact
    E.not_gt v
 exact j w .nil hm (by simpa using B.edges_nodup) (by simpa using h)
open scoped Classical in
private lemma p3_c2 {d k : ℕ} (hn : 256 ≤ d) (hk : 1 ≤
 k) (c3 : Even d) (j : SimpleGraph (Fin (d ^ (2 * (4 *
  k))))) (a1 : j.IsRegularOfDegree d) (hg0 : (2 * k : ℕ∞) <
   j.egirth) {o : ℝ} (c1 : HasSpectralBound j o) : ∃ G : SimpleGraph (Fin (d ^ (2 * (4 * k)))),
    G.IsRegularOfDegree (d + 1) ∧
  (2 * k : ℕ∞) < G.egirth ∧ HasSpectralBound G (o + 1) := by
 let N:=d^(2*(4*k)); let K:=2*k
 let O:(Fin N→Fin N)→SimpleGraph (Fin N) := fun f=>fromRel fun x y=>f x=y
 have ga:∀{f} (E:Involutive f) {x y},(O f).Adj x y↔x≠y∧f x=y :=fun E=>⟨fun⟨n,h⟩=>⟨n,h.elim id fun
  e=>by rw[←e,E]⟩, fun⟨n,e⟩=>⟨n,Or.inl e⟩⟩
 let ok (f:Fin N→Fin N):=Involutive f∧(∀z,¬j.Adj z (f z))∧(K:ℕ∞)<(j⊔O f).egirth
 let W (f:Fin N→Fin N):=univ.filter fun z=>f z≠z;let A (f:Fin N→Fin N) (a b z:Fin N):=swap a b (f z)
 have S:∀{f a b} (E:Involutive f),(f a=a∧f b=b∨f a=b) →(∀z,z≠a→z≠b→A f a b z=f z)∧Involutive (A f a
  b) := fun{f a b} E h=>by
  have nb:∀{z},z≠a→z≠b → f z≠a∧f z≠b := fun{z} J L=>⟨fun e=>h.elim (fun c =>
    J (E z▸e ▸ c.1)) fun c=>L (E z▸e ▸ c), fun e=>h.elim (fun c =>
      L (E z▸e ▸ c.2)) fun c=>J (E z▸e ▸ c▸E a)⟩
  have ot:∀z,z≠a→z≠b→A f a b z=f z := fun z J L =>
    swap_apply_of_ne_of_ne (nb J L).1 (nb J L).2
  refine⟨ot, fun z => ?_⟩
  by_cases J:z=a
  · subst J;rcases h with⟨c,e⟩|c;exacts[by simp[A,c,e], by simp[A,c]]
  by_cases L:z=b
  · subst L;rcases h with⟨c,e⟩|c; · simp[A,c,e]
    have:f z=a:=c▸E a;simp[A,this]
  rw[ot z J L,ot (f z) (nb J L).1 (nb J L).2,E z]
 have V:∀{f a b},ok f→a≠b → f a=a → f b=b→(K:ℕ∞)≤(j⊔O f).edist a b → ok (A f a b)∧j⊔O (A f a b)=j⊔O
  f⊔fromEdgeSet {s(a,b)} := fun{f a b} h ab fa fb ed =>
    by
  rcases S h.1 (Or.inl ⟨fa,fb⟩)with⟨ot,iv⟩
  have hE:j⊔O (A f a b)=j⊔O f⊔fromEdgeSet {s(a,b)}:=by
   ext x y;simp only[sup_adj,ga iv,ga h.1,fromEdgeSet_adj,Set.mem_singleton_iff,Sym2.eq_iff]
   by_cases xa:x=a; · subst xa;simp[A,fa];tauto
   by_cases xb:x=b; · subst xb;simp[A,fb,ab.symm];tauto
   change j.Adj x y∨x≠y∧A f a b x=y↔_;rw[ot x xa xb];tauto
  have nG:¬j.Adj a b := fun g=>ed.not_gt ((edist_le (Walk.cons
   (show(j⊔O f).Adj a b from Or.inl g) .nil)).trans_lt (by exact_mod_cast (show 1<K by omega)))
  refine⟨⟨iv, fun z => ?_,hE▸p3_c1 h.2.2 ed⟩,hE⟩
  by_cases J:z=a; · subst J;simpa[A,fa]using nG
  by_cases L:z=b; · subst L;simpa[A,fb]using fun g=>nG g.symm
  rw[ot z J L];exact h.2.1 z
 rcases exists_max_image (univ.filter ok) (fun f=>(W f).card) ⟨id,p3_F.2 ⟨mem_univ _,
  fun _=>rfl, fun _=>j.loopless.irrefl _, by
   rwa[show j⊔O id=j by ext x y;simp[O,fromRel_adj,eq_comm]]⟩⟩with⟨f,b6,a9⟩
 have E:ok f:=(p3_F.1 b6).2; let H:=j⊔O f
 have a8:∀{g u},ok g → f u=u → g u≠u→W f⊆W g→False := fun{g u} hg P gu hs =>
   (a9 g (p3_m hg)).not_gt (card_lt_card (Finset.ssubset_iff_subset_ne.2
   ⟨hs, fun e=>by have m:u∈W g:=p3_m gu;rw[←e]at m;exact(p3_F.1 m).2 P⟩))
 have b4:∀z,f z≠z := fun u=>by_contra fun P=>by
  rw[not_not]at P
  have cM:(W f).card=2*(univ.filter fun z=>z<f z).card:=by
   rw[show W f=(univ.filter fun z=>z<f z)∪univ.filter fun z=>f z<z by
    ext z;simp only[W,mem_union,p3_F,mem_univ,true_and]
    exact⟨fun h=>(lt_or_gt_of_ne h).symm, fun h=>h.elim ne_of_gt ne_of_lt⟩,
    card_union_of_disjoint (disjoint_left.2 fun _ a b=>lt_asymm (p3_F.1 a).2 (p3_F.1 b).2),
    ←card_image_of_injective (univ.filter fun z=>f z<z) E.1.injective,
    show(univ.filter fun z=>f z<z).image f=univ.filter fun z=>z<f z by
     ext z;rw[mem_image];exact⟨fun⟨w,h,e⟩ =>
       p3_m (by subst e;simpa[E.1 w]using(p3_F.1 h).2), fun h=>⟨f z,
        p3_m (by simpa[E.1 z]using(p3_F.1 h).2),E.1 z⟩⟩,two_mul]
  rcases p3_Y (F:=insert u (W f)) (by
   have b5:(insert u (W f)).card≤N:=(card_le_univ _).trans_eq (Fintype.card_fin N)
   rw[card_insert_of_notMem (by simp[W,P]),cM]at b5 ⊢
   rcases c3.pow_of_ne_zero (n:=2*(4*k)) (by omega)with⟨m,hm⟩
   have hN:N=m+m:=hm;generalize (univ.filter fun z=>z<f z).card =c at b5 ⊢;omega)with⟨v,b3⟩
  simp only[mem_insert,W,p3_F,mem_univ,true_and,not_or,not_not]at b3
  rcases b3 with⟨b1,hv⟩; let B:=p3_o (fun z=>univ.filter (H.Adj z)) {u,v} K
  have a6:∀a∈({u,v}:Finset _),∀b∉B,(K:ℕ∞)<H.edist a b := fun a ha b hb =>
    not_le.1 fun h=>hb (by
    rcases H.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top h)with⟨p,hp⟩
    have wk:∀{x y} (q:H.Walk x y),y∈({u,v}:Finset _) →
     x∈p3_o (fun z=>univ.filter (H.Adj z)) {u,v} q.length:=by
     intro x y q;induction q with
     | nil=>exact id
     | @cons _ _ _ hxz _ ih =>
      intro hy;exact mem_union_right _ (mem_biUnion.2 ⟨_,ih hy,p3_m hxz.symm⟩)
    exact p3_S _ _ (by rw[Walk.length_reverse];exact_mod_cast hp.trans_le h) (wk p.reverse ha))
  have hF:(B∪B.image f).card<N:=by
   have hB:B.card≤2*(2*d)^K:=(p3_X (D:=d+1) (fun z=>(p3_Q (t :=insert (f z) (j.neighborFinset z))
    fun w hw=>((p3_F.1 hw).2).elim (fun g =>
       mem_insert_of_mem ((j.mem_neighborFinset z w).2 g)) fun g =>
         mem_insert.2 (Or.inl ((ga E.1).1 g).2.symm)).trans ((card_insert_le _ _).trans (by
          simp[a1 z]))) _ K).trans (Nat.mul_le_mul ((card_insert_le u {v}).trans (by simp)) (p3_W
           (by omega) _))
   have:4*(2*d)^K<N:=(Nat.mul_lt_mul_of_lt_of_le (show 4<d by omega)
    (show(2*d)^K≤d^(3*k)by
     dsimp only[K];rw[mul_pow,pow_mul 2 2 k, show 3*k=k+2*k by
      omega,pow_add];exact Nat.mul_le_mul_right _ (p3_W (by omega) k))
    (Nat.one_le_pow _ _ (by omega))).trans_le ((pow_succ' d _).symm.trans_le (Nat.pow_le_pow_right
     (by omega) (by omega)))
   have:=(card_union_le B (B.image f)).trans (Nat.add_le_add_left card_image_le B.card);linarith
  rcases p3_Y hF with⟨x,T⟩;simp only[mem_union,not_or]at T
  have b2:∀a∈({u,v}:Finset _),∀b∉B,a≠b := fun a ha b hb e=>not_lt_zero (by
   have h:=a6 a ha b hb;rwa[e,SimpleGraph.edist_self]at h)
  have ux:=b2 u (by simp) x T.1
  have a0:x≠f x := fun hx =>
    a8 (V E ux P hx.symm (a6 u (by simp) x T.1).le).1 P (by simp[A,P,ux.symm]) fun z hz =>
      p3_m (by
    have nz:=(p3_F.1 hz).2
    rwa[(S E.1 (Or.inl ⟨P,hx.symm⟩)).1 z (fun e=>nz (e▸P)) (fun e=>nz (e▸hx.symm))])
  let y:=f x; have Q:f y=x:=E.1 x; have b8:y∉B := fun m=>T.2 (mem_image.2 ⟨y,m,Q⟩)
  rcases S E.1 (Or.inr (rfl:f x=y))with⟨Y,a3⟩; have U:A f x y x=x:=by simp[A,y]
  have a2:A f x y y=y:=by dsimp only[A];rw[Q,swap_apply_left]
  let Z:=j⊔O (A f x y)
  have a5:Z=H\fromEdgeSet {s(x,y)}:=by
   ext a b;rw[sup_adj,sdiff_adj,sup_adj,ga a3,ga E.1]
   simp only[fromEdgeSet_adj,Set.mem_singleton_iff,Sym2.eq_iff]
   have sd {q} (hq:q=x∧f q=y∨q=y∧f q=x) (fq:A f x y q=q):j.Adj q b∨q≠b ∧A f x y q=b ↔
    (j.Adj q b∨q≠b∧f q=b)∧¬((q=x∧b=y∨q=y∧b=x)∧q≠b):=by
    rw[fq];refine⟨fun h => let g:=h.resolve_right fun c=>c.1 c.2;⟨Or.inl g, fun⟨c,_⟩ =>
      E.2.1 q (by rcases c with⟨rfl,rfl⟩|⟨rfl,rfl⟩;exacts[g,Q▸g])⟩,
     fun⟨h,n⟩=>Or.inl (h.resolve_right fun⟨ne,e⟩=>n ⟨by rcases hq with⟨rfl,g⟩|⟨rfl,
                                                                 g⟩<;>simp[←e,g],ne⟩)⟩
   by_cases ax:a=x; · rw[ax];exact sd (Or.inl ⟨rfl,rfl⟩) U
   by_cases ay:a=y; · rw[ay];exact sd (Or.inr ⟨rfl,Q⟩) a2
   rw[Y a ax ay];tauto
  have h1:ok (A f x y):=⟨a3, fun z=>by
   by_cases zx:z=x; · subst zx;simp[U]
   by_cases zy:z=y; · subst zy;simp[a2]
   rw[Y z zx zy];exact E.2.1 z, by
    change _<Z.egirth;rw[a5];exact E.2.2.trans_le (egirth_anti sdiff_le)⟩
  have I:∀a∈({u,v}:Finset _),∀b∈({x,y}:Finset _),(K:ℕ∞)≤Z.edist a b∧a≠b := fun a ha b hb=>by
   have nb:b∉B:=by
    rcases mem_insert.1 hb with rfl|hb;exacts[T.1,(mem_singleton.1 hb)▸b8]
   exact⟨(a6 a ha b nb).le.trans (a5▸edist_anti sdiff_le),b2 a ha b nb⟩
  have uy:=(I u (by simp) y (by simp)).2; have vx:=(I v (by simp) x (by simp)).2
  have vy:=(I v (by simp) y (by simp)).2; have a4:A f x y u=u:=(Y u ux uy).trans P
  have b7:A f x y v=v:=(Y v vx vy).trans hv
  rcases V h1 ux a4 U (I u (by simp) x (by simp)).1 with⟨h2,c2⟩
  have o2:=(S a3 (Or.inl ⟨a4,U⟩)).1; have b0:A (A f x y) u x v=v:=(o2 v b1 vx).trans b7
  have a7:A (A f x y) u x y=y:=(o2 y uy.symm a0.symm).trans a2
  have c0 (w t):min (Z.edist w t) (1+min (Z.edist u t) (Z.edist x t)) ≤(Z⊔fromEdgeSet {s(u,
   x)}).edist w t:=le_iInf fun p=>by
   induction p with
   | nil=>simp
   | @cons _ b c h _ ih =>
    simp only[Walk.length_cons,Nat.cast_add,Nat.cast_one]
    exact h.elim (fun h1=>(min_cases (Z.edist b c) (1 +min (Z.edist u c) (Z.edist x c))).elim
     (fun⟨e,_⟩ =>
       min_le_of_left_le ((SimpleGraph.edist_triangle.trans (add_le_add_right (e▸ih) _)).trans
        ((add_comm _ _).trans_le (add_le_add_right (edist_le (Walk.cons h1 .nil)) _)))) fun⟨e,
         _⟩=>min_le_of_right_le ((e▸ih).trans le_self_add)) fun⟨he,_⟩ =>
           min_le_of_right_le ((add_comm (1:ℕ∞) _).trans_le (add_le_add_left ((le_min (by
            rcases Sym2.eq_iff.1 he with⟨_,rfl⟩|⟨_,rfl⟩<;>simp) le_add_self).trans ih) 1))
  rcases V h2 vy b0 a7 (c2▸(le_min (I v (by simp) y (by simp)).1 (le_add_of_le_right
   (le_min (I u (by simp) y (by simp)).1 (a5▸le_iInf fun p=>by_contra fun h=>by
    have hq:p.bypass.length<K :=p.length_bypass_le_length.trans_lt (by exact_mod_cast not_le.1 h)
    have hc:(Walk.cons (show H.Adj y x from Or.inr ((ga E.1).2 ⟨a0.symm,Q⟩)) (p.bypass.mapLe
     sdiff_le)).IsCycle :=(Walk.cons_isCycle_iff _ _).2 ⟨p.bypass_isPath.mapLe sdiff_le, fun m=>by
      simp only[Walk.edges_map,Hom.coe_ofLE,Sym2.map_id,List.mem_map,id_eq,exists_eq_right]at m
      exact(p.bypass.adj_of_mem_edges m).2 ⟨Sym2.eq_swap,a0.symm⟩⟩
    exact E.2.2.not_ge (((iInf₂_le y _).trans (iInf_le _ hc)).trans (by
     rw[Walk.length_cons];exact_mod_cast (show(p.bypass.mapLe sdiff_le).length+1≤K by
      simpa using hq))))))).trans
   (c0 v y))with⟨h3,_⟩
  have b9:A (A f x y) u x u=x:=by simp[A,a4]
  have o3:=(S h2.1 (Or.inl ⟨b0,a7⟩)).1
  exact a8 h3 P (by rw[o3 u (Ne.symm b1) uy,b9];exact ux.symm) fun z hz=>p3_m (by
   have nz:=(p3_F.1 hz).2
   by_cases zx:z=x; · subst zx;rw[o3 z vx.symm a0];change swap u z (A f z y z)≠z;rw[U,
    swap_apply_right];exact ux
   by_cases zy:z=y; · rw[zy];change swap v y (A (A f x y) u x y)≠y;rw[a7,swap_apply_right];exact vy
   rwa[o3 z (fun e=>nz (e▸hv)) zy,o2 z (fun e=>nz (e▸P)) zx,Y z zx zy])
 have ha:∀x y,H.Adj x y↔j.Adj x y∨f x=y := fun x y=>by
  simp only[H,sup_adj,ga E.1]
  exact⟨fun h=>h.imp_right And.right, fun h=>h.imp_right fun e=>⟨fun c =>
    b4 x (e.trans c.symm),e⟩⟩
 refine⟨H, fun z=>by
  rw[←H.card_neighborFinset_eq_degree]
  refine(congrArg card (show _=insert (f z) (j.neighborFinset z)by
   ext w;simp[mem_neighborFinset,ha,eq_comm,or_comm])).trans ?_
  rw[card_insert_of_notMem (by simp[mem_neighborFinset,E.2.1 z]),card_neighborFinset_eq_degree,a1
   z],
  E.2.2, fun g hg => ?_⟩
 have hm (x):(graphAdjMatrix H).mulVec g x=(graphAdjMatrix j).mulVec g x+g (f x):=by
  have h1 (y):graphAdjMatrix H x y*g y=graphAdjMatrix j x y*g y + if f x =y then g y else 0:=by
   by_cases c:j.Adj x y<;>by_cases e:f x=y; · exact(E.2.1 x (e▸c)).elim
   all_goals simp[graphAdjMatrix,ha,c,e]
  simp_rw[mulVec,dotProduct,h1];simp[sum_add_distrib]
 have hM : |∑x,g x*g (f x)| ≤ ∑x,g x^2:=((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g :=fun x=>(g
  x^2+g (f x)^2)/2) fun x _=>by
    rw[abs_mul];nlinarith [sq_nonneg (|g x| - |g (f x)|),sq_abs (g x),sq_abs (g (f x))])).trans_eq
   (by simp only[add_div,sum_add_distrib,←sum_div]
       rw[show(∑i,g (f i)^2)=∑i,g i^2 from sum_comp (⟨f,f,E.1,E.1⟩:Perm _) fun x =>
         g x^2];ring)
 simp only[hm,mul_add,sum_add_distrib,add_mul,one_mul]
 linarith [abs_add_le (∑x,g x*(graphAdjMatrix j).mulVec g x) (∑x,g x*g (f x)),c1 g hg]
open scoped Classical in
private lemma p3_c3 {N n : ℕ} (j : 1 ≤
 N) {G : SimpleGraph (Fin N)} (o : G.IsRegularOfDegree n) {d : ℝ} (q : HasSpectralBound G d) (w : d
  < n) :
 G.Connected := by
 suffices hr:∀y,G.Reachable ⟨0,j⟩ y from @Connected.mk _ G (fun a b =>
   (hr a).symm.trans (hr b)) ⟨⟨0,j⟩⟩
 intro y;by_contra u; let C:=univ.filter (G.Reachable ⟨0,j⟩)
 have B:C.card<N:=(card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_univ C, fun e =>
   u (p3_F.1 (e▸mem_univ y)).2⟩)).trans_eq (by simp)
 let v:Fin N→ℝ := fun x => if x∈C then(N:ℝ)-C.card else -C.card
 have p:univ.sum v=0:=by
  simp only[v,sum_ite,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  rw[show univ.filter (· ∉ C)=Cᶜ by ext;simp,card_compl,Fintype.card_fin,Nat.cast_sub B.le];ring
 have z:∀x,(graphAdjMatrix G).mulVec v x=n*v x := fun x=>by
  rw[mulVec,dotProduct,sum_congr rfl fun y _ => show graphAdjMatrix G x y*v y =
   graphAdjMatrix G x y*v x by
    by_cases h:G.Adj x y;swap; · simp[graphAdjMatrix,h]
    simp[graphAdjMatrix,h,v,C, show G.Reachable ⟨0,j⟩ x↔G.Reachable ⟨0,j⟩ y from⟨fun r =>
      r.trans h.reachable, fun r=>r.trans h.symm.reachable⟩],
   ←sum_mul, show ∑y,graphAdjMatrix G x y=n by
    simp only[graphAdjMatrix,←sum_filter,sum_const,nsmul_eq_mul,mul_one,←o x,
     ←G.card_neighborFinset_eq_degree]
    exact congrArg Nat.cast (congrArg card (by ext;simp[mem_neighborFinset]))]
 have E:0<∑x,v x^2:=lt_of_lt_of_le (b:=v ⟨0,j⟩^2)
  (by simp only[v,if_pos (show⟨0,j⟩∈C by
       simp[C])];exact sq_pos_of_pos (by linarith [show(C.card:ℝ)<N by exact_mod_cast B]))
  (single_le_sum (fun _ _=>sq_nonneg _) (mem_univ _))
 have A:=q v p
 simp only[z, fun x=>mul_left_comm (v x) (n:ℝ) (v x),←sq,←mul_sum,abs_of_nonneg (mul_nonneg (p3_C n)
  E.le)]at A
 exact w.not_ge (le_of_mul_le_mul_right A E)
end
open scoped Classical in
private lemma p3_broder_shamir_core
    (hbass : ∀ (r N m : ℕ) (π : Fin r → Equiv.Perm (Fin N)), 1 ≤ r → 1 ≤ m →
      Matrix.trace (permHashimotoMatrix π ^ (2 * m)) =
        (2 * (r : ℝ) - 2) * (N : ℝ) +
          Matrix.trace (Polynomial.aeval (permAdjMatrix π)
            (sphericalChebT (2 * (r : ℝ) - 1) (2 * m)))) :
    (∀ r m : ℕ, 1 ≤ r → 1 ≤ m →
      (Finset.univ.filter
        (fun w : Fin (2 * m) → Bool × Fin r => IsCyclicallyReducedWord w)).card =
          (2 * r - 1) ^ (2 * m) + (2 * r - 1)) ∧
    (∀ r k : ℕ, 32 ≤ r → 1 ≤ k →
      let m : ℕ := 4 * k
      let N : ℕ := (2 * r) ^ (2 * m)
      (Finset.univ.sum (fun π : Fin r → Equiv.Perm (Fin N) =>
          Matrix.trace (permHashimotoMatrix π ^ (2 * m)) -
            (2 * (r : ℝ) - 1) ^ (2 * m)) ≤
        ((2 * (r : ℝ)) ^ (3 * m)) *
          (Fintype.card (Fin r → Equiv.Perm (Fin N)) : ℝ)) ∧
      ∃ G₀ : SimpleGraph (Fin N),
        G₀.IsRegularOfDegree (2 * r) ∧
        (2 * k : ℕ∞) < G₀.egirth ∧
        HasSpectralBound G₀ (3 * (2 * (r : ℝ)) ^ ((3 : ℝ) / 4) + 2)) :=
  ⟨p3_1, fun _ _ hr hk => ⟨p3_b1 hr hk, p3_a4 hbass hr hk⟩⟩
open scoped Classical in
private lemma p3_exists_expander_core
    (hbass : ∀ (r N m : ℕ) (π : Fin r → Equiv.Perm (Fin N)), 1 ≤ r → 1 ≤ m →
      Matrix.trace (permHashimotoMatrix π ^ (2 * m)) =
        (2 * (r : ℝ) - 2) * (N : ℝ) +
          Matrix.trace (Polynomial.aeval (permAdjMatrix π)
            (sphericalChebT (2 * (r : ℝ) - 1) (2 * m))))
    (k n : ℕ) (hk : 1 ≤ k) (hn : 257 ≤ n) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      N = (2 * (n / 2)) ^ (8 * k) ∧
      G.Connected ∧
      G.IsRegularOfDegree n ∧
      (2 * k : ℕ∞) < G.egirth ∧
      HasSpectralBound G (4 * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
 let r:=n/2; set t:ℝ:=(n:ℝ)^((3:ℝ)/4)
 have hnr:(257:ℝ)≤n:=by exact_mod_cast hn
 have hp4:t^4=(n:ℝ)^3:=by
  rw[←Real.rpow_natCast,←Real.rpow_mul (by linarith)];norm_num
 have h64:(64:ℝ)≤t :=
   p3_a1 (by linarith) (by linarith [pow_le_pow_left₀ (by norm_num:(0 : ℝ)≤257) hnr 3])
 have hlt:4*t<n:=by_contra fun h=>by
  have h0:=pow_le_pow_left₀ (by linarith) (not_lt.1 h) 4
  rw[mul_pow,hp4, show(n:ℝ)^4=n*n^3 by ring]at h0
  nlinarith [pow_pos (show(0:ℝ)<n by linarith) 3]
 have hrle:(2*r:ℝ)^((3:ℝ)/4)≤t:=Real.rpow_le_rpow
  (by exact_mod_cast Nat.zero_le (2*r)) (by exact_mod_cast (show 2*r≤n by
                                               omega)) (by norm_num)
 rcases p3_a4 hbass (r:=r) (k:=k) (by omega) hk with⟨G₀,hr0,hg0,hs0⟩
 have⟨G,rg,gg,C,sg,le⟩:∃G:SimpleGraph (Fin ((2*r)^(2*(4*k)))),G.IsRegularOfDegree n∧(2*k:ℕ∞)<
  G.egirth∧∃C,HasSpectralBound G C∧C≤4*t :=
  if h:n % 2=0 then⟨G₀,(show 2*r=n by omega)▸hr0,hg0,_,hs0, by linarith⟩
  else let⟨G,a,b,c⟩:=p3_c2 (by omega) hk ⟨r, by omega⟩ G₀ hr0 hg0 hs0
   ⟨G,(show 2*r+1=n by omega)▸a,b,_,c, by linarith⟩
 have s:HasSpectralBound G (4*t) := fun v hv =>
   (sg v hv).trans (mul_le_mul_of_nonneg_right le (Finset.sum_nonneg fun _ _=>sq_nonneg _))
 exact⟨_,G, by rw[show 2*(4*k)=8*k by
                  omega],p3_c3 (Nat.one_le_pow _ _ (by omega)) rg s hlt,rg,gg,s⟩

open scoped Classical in
/-- Exact enumeration of cyclically reduced port words of even length `2 * m` together with the
expected non-backtracking Hashimoto trace bound and resulting spectral permutation-lift existence at
`N = (2 * r) ^ (8 * k)` for all `r >= 32` and `k >= 1`. -/
theorem broder_shamir_nonbacktracking_expectation :
    (∀ r m : ℕ, 1 ≤ r → 1 ≤ m →
      (Finset.univ.filter
        (fun w : Fin (2 * m) → Bool × Fin r => IsCyclicallyReducedWord w)).card =
          (2 * r - 1) ^ (2 * m) + (2 * r - 1)) ∧
    (∀ r k : ℕ, 32 ≤ r → 1 ≤ k →
      let m : ℕ := 4 * k
      let N : ℕ := (2 * r) ^ (2 * m)
      (Finset.univ.sum (fun π : Fin r → Equiv.Perm (Fin N) =>
          Matrix.trace (permHashimotoMatrix π ^ (2 * m)) -
            (2 * (r : ℝ) - 1) ^ (2 * m)) ≤
        ((2 * (r : ℝ)) ^ (3 * m)) *
          (Fintype.card (Fin r → Equiv.Perm (Fin N)) : ℝ)) ∧
      ∃ G₀ : SimpleGraph (Fin N),
        G₀.IsRegularOfDegree (2 * r) ∧
        (2 * k : ℕ∞) < G₀.egirth ∧
        HasSpectralBound G₀ (3 * (2 * (r : ℝ)) ^ ((3 : ℝ) / 4) + 2)) :=
  p3_broder_shamir_core hashimoto_five_term_and_bass_ihara.{0}.2

open scoped Classical in
/-- Self-contained existence of finite connected `n`-regular simple graphs with girth strictly
greater than `2 * k` and nontrivial adjacency spectral bound `4 * n ^ (3 / 4)` for every `k >= 1`
and every (even or odd) degree `n >= 257`. -/
theorem exists_high_girth_expander_all_degrees (k n : ℕ) (hk : 1 ≤ k) (hn : 257 ≤ n) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      N = (2 * (n / 2)) ^ (8 * k) ∧
      G.Connected ∧
      G.IsRegularOfDegree n ∧
      (2 * k : ℕ∞) < G.egirth ∧
      HasSpectralBound G (4 * (n : ℝ) ^ ((3 : ℝ) / 4)) :=
  p3_exists_expander_core hashimoto_five_term_and_bass_ihara.{0}.2 k n hk hn

open scoped Classical in
private lemma p12_expander_spec_ratio {N : ℕ} (G : SimpleGraph (Fin N)) (k n : ℕ)
    (hk : 1 ≤ k) (hn257 : 257 ≤ n) (hnbig : (500 * k ^ 2 * 64) ^ 6 ≤ n)
    [Nonempty (Fin N)] (hreg : G.IsRegularOfDegree n)
    (hspec : HasSpectralBound G (4 * (n : ℝ) ^ ((3 : ℝ) / 4))) :
    2 * Real.sqrt ((n : ℝ) - 1) ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 4) ∧
    500 * (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) / 3) ≤
      (((n : ℝ) - 1) /
        hashimotoRadius ((n : ℝ) - 1) (4 * (n : ℝ) ^ ((3 : ℝ) / 4))) ^ (2 * k) := by
  set q : ℝ := (n : ℝ) - 1
  set Λ : ℝ := 4 * (n : ℝ) ^ ((3 : ℝ) / 4)
  set ρ : ℝ := hashimotoRadius q Λ
  have hnr : (257 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn257
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hqpos : 0 < q := by simp only [q]; linarith
  have hΛ : 2 * Real.sqrt q ≤ Λ := by
    have h1 : Real.sqrt q ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by simp only [q]; linarith)
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h3 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (le_of_lt hnpos) _
    simp only [Λ]; linarith
  refine ⟨hΛ, ?_⟩
  have hrad := (hashimoto_spectral_norm_and_mixing G n Λ (by omega) hreg hΛ hspec).1
  have hρpos : 0 < ρ := lt_of_lt_of_le (Real.sqrt_pos.mpr hqpos) hrad.1
  have hqr : (1 / 8 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ q / ρ := by
    have hqn : (1 / 2 : ℝ) * (n : ℝ) ≤ q := by simp only [q]; linarith
    have hΛpos : 0 < Λ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hnpos _)
    calc (1 / 8 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4)
        = ((1 / 2 : ℝ) * (n : ℝ)) / Λ := by
            refine (eq_div_iff (ne_of_gt hΛpos)).mpr ?_; simp only [Λ]
            have : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) = (n : ℝ) := by
              rw [← Real.rpow_add hnpos]; norm_num
            linarith
      _ ≤ q / Λ := div_le_div_of_nonneg_right hqn (le_of_lt hΛpos)
      _ ≤ q / ρ := div_le_div_of_nonneg_left (le_of_lt hqpos) hρpos hrad.2.1
  have hpow : (n : ℝ) ^ ((k : ℝ) / 2) / (64 : ℝ) ^ k ≤ (q / ρ) ^ (2 * k) := by
    refine le_trans ?_ (pow_le_pow_left₀
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hnpos) _)) hqr (2 * k))
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 4)),
      ← Real.rpow_mul (le_of_lt hnpos)]
    have he : (1 / 4 : ℝ) * ((2 * k : ℕ) : ℝ) = (k : ℝ) / 2 := by push_cast; ring
    have h8 : (1 / 8 : ℝ) ^ (2 * k) = ((64 : ℝ) ^ k)⁻¹ := by
      rw [pow_mul, ← inv_pow]; norm_num
    rw [he, h8, div_eq_mul_inv, mul_comm]
  have hn6 : 500 * (k : ℝ) ^ 2 * 64 ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have hbr : (500 * (k : ℝ) ^ 2 * 64) ^ 6 ≤ (n : ℝ) := by exact_mod_cast hnbig
    have hnn : 0 ≤ 500 * (k : ℝ) ^ 2 * 64 := by nlinarith
    have hr := Real.rpow_le_rpow (pow_nonneg hnn 6) hbr (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    have he6 : ((6 : ℕ) : ℝ) * (1 / 6) = 1 := by norm_num
    rwa [← Real.rpow_natCast (500 * (k : ℝ) ^ 2 * 64), ← Real.rpow_mul hnn,
      he6, Real.rpow_one] at hr
  have hratio : 500 * (k : ℝ) ^ 2 ≤ (n : ℝ) ^ ((k : ℝ) / 6) / (64 : ℝ) ^ k := by
    have h1 : 500 * (k : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 6) / 64 := by linarith
    have hpk : 500 * (k : ℝ) ^ 2 ≤ (500 * (k : ℝ) ^ 2) ^ k :=
      le_self_pow₀ (by nlinarith) (by omega)
    have hpk2 := pow_le_pow_left₀ (show 0 ≤ 500 * (k : ℝ) ^ 2 by nlinarith) h1 k
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 6)),
      ← Real.rpow_mul (le_of_lt hnpos), show (1 / 6 : ℝ) * (k : ℝ) = (k : ℝ) / 6 by ring]
      at hpk2
    linarith
  calc 500 * (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) / 3)
      ≤ ((n : ℝ) ^ ((k : ℝ) / 6) / (64 : ℝ) ^ k) * (n : ℝ) ^ ((k : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg (le_of_lt hnpos) _)
    _ = (n : ℝ) ^ ((k : ℝ) / 2) / (64 : ℝ) ^ k := by
        have : (n : ℝ) ^ ((k : ℝ) / 2) =
            (n : ℝ) ^ ((k : ℝ) / 6) * (n : ℝ) ^ ((k : ℝ) / 3) := by
          rw [← Real.rpow_add hnpos]; congr 1; ring
        rw [this]; ring
    _ ≤ (q / ρ) ^ (2 * k) := hpow

open scoped Classical in
/-- Simultaneous explicit resolution of the chopping-game form of Conjecture 6.6 and its
strengthenings to Alice-first and Bob-first `d`-round protocols (with explicit constant
`c = 1 / (4 * d)`), unbounded-round binary protocol trees, asymmetric two-round protocols,
public-coin randomized protocols of error `1 / 3`, and nondeterministic terminal rectangle
covers. -/
theorem high_girth_chopping_and_all_model_resolution (k : ℕ) (hk : 1 ≤ k) :
    ∃ n₀ : ℕ, 257 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
        G.Connected ∧ G.IsRegularOfDegree n ∧ (2 * k : ℕ∞) < G.egirth ∧
        HasSpectralBound G (4 * (n : ℝ) ^ ((3 : ℝ) / 4)) ∧
        (∀ d m : ℕ, 1 ≤ d → GraphDistChop G k d m Finset.univ Finset.univ →
          (n : ℝ) ^ ((k : ℝ) / (3 * (d : ℝ))) ≤ (m : ℝ)) ∧
        (∀ (d L : ℕ) (P : GraphDistProtocol (Fin N) d L),
          2 ≤ d → 2 ^ (12 * d) ≤ n →
          (SolvesGraphDist G k P ∨ SolvesGraphDistBobFirst G k P) →
            (1 / (4 * (d : ℝ))) * (k : ℝ) * Real.logb 2 (n : ℝ) ≤ (L : ℝ)) ∧
        (∀ T : BinaryGraphProtocol (Fin N), SolvesBinaryGraphDist G k T →
          ((k : ℝ) / 3) * Real.logb 2 (n : ℝ) ≤ (T.depth : ℝ)) ∧
        (∀ (M₁ M₂ : ℕ) (P : AsymTwoRoundProtocol (Fin N) M₁ M₂), SolvesAsymTwoRound G k P →
          (n : ℝ) ^ ((k : ℝ) / 3) ≤ (M₁ : ℝ)) ∧
        (∀ (C : ℕ) (Ω : Type) [Fintype Ω] [Nonempty Ω] (R : Ω → BinaryGraphProtocol (Fin N)),
          SolvesPublicCoinGraphDist G k C (1 / 3) R →
            ((k : ℝ) / 3) * Real.logb 2 (n : ℝ) ≤ (C : ℝ)) ∧
        (∀ R : ℕ, HasTerminalRectCover G k R →
          (n : ℝ) ^ ((k : ℝ) / 3) ≤ (R : ℝ)) := by
  refine ⟨max 257 ((500 * k ^ 2 * 64) ^ 6), le_max_left _ _, fun n hn => ?_⟩
  have hn257 : 257 ≤ n := le_trans (le_max_left _ _) hn
  have hnbig : (500 * k ^ 2 * 64) ^ 6 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨N, G, _, hconn, hreg, hgirth, hspec⟩ :=
    exists_high_girth_expander_all_degrees k n hk hn257
  have hne : Nonempty (Fin N) := hconn.nonempty
  set q : ℝ := (n : ℝ) - 1
  set Λ : ℝ := 4 * (n : ℝ) ^ ((3 : ℝ) / 4)
  set ρ : ℝ := hashimotoRadius q Λ
  have hnr : (257 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn257
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hΛ, hmain⟩ := p12_expander_spec_ratio G k n hk hn257 hnbig hreg hspec
  have hT4 := spectral_chopping_and_protocol_lower_bounds G n k Λ (by omega) hk hreg hgirth hΛ hspec
  have hT5 := distributional_randomized_and_nondeterministic_bounds G n k Λ (by omega) hk hreg
    hgirth hΛ hspec
  have hlog2 : ∀ {b : ℝ}, (n : ℝ) ^ ((k : ℝ) / 3) ≤ (2 : ℝ) ^ b →
      ((k : ℝ) / 3) * Real.logb 2 (n : ℝ) ≤ b := by
    intro b hle
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos hnpos _) hle
    rwa [Real.logb_rpow_eq_mul_logb_of_pos hnpos,
      Real.logb_rpow (by norm_num) (by norm_num)] at hl
  have hk2pos : 0 < 500 * (k : ℝ) ^ 2 := by nlinarith
  refine ⟨N, G, hconn, hreg, hgirth, hspec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d m hd hch
    have hb := hT4.2.2.1 d m hch
    have hmd : (n : ℝ) ^ ((k : ℝ) / 3) ≤ (m : ℝ) ^ d := by
      have : 500 * (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) / 3) ≤
          500 * (k : ℝ) ^ 2 * (m : ℝ) ^ d := by
        have : 225 * (k : ℝ) ^ 2 * (m : ℝ) ^ d ≤ 500 * (k : ℝ) ^ 2 * (m : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg (Nat.cast_nonneg m) d)
        linarith
      exact le_of_mul_le_mul_left this hk2pos
    have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hnpos) _) hmd
      (le_of_lt (one_div_pos.mpr hdr))
    rw [← Real.rpow_mul (le_of_lt hnpos),
      ← Real.rpow_natCast (m : ℝ), ← Real.rpow_mul (Nat.cast_nonneg m),
      mul_one_div_cancel (ne_of_gt hdr), Real.rpow_one,
      show (k : ℝ) / 3 * (1 / (d : ℝ)) = (k : ℝ) / (3 * (d : ℝ)) by ring] at hr
    exact hr
  · intro d L P hd h2d hP
    have hb := hT4.2.2.2.1 d L P hP
    have h2le : ((2 : ℝ) ^ (L + 1) - 1) ^ d ≤ ((2 : ℝ) ^ (((L : ℝ) + 1) * (d : ℝ))) := by
      have h1 : ((2 : ℝ) ^ (L + 1) - 1) ^ d ≤ ((2 : ℝ) ^ (L + 1)) ^ d :=
        pow_le_pow_left₀ (by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (L + 1) := one_le_pow₀ (by norm_num); linarith)
          (by linarith) d
      have h2 : ((2 : ℝ) ^ (L + 1)) ^ d = (2 : ℝ) ^ (((L : ℝ) + 1) * (d : ℝ)) := by
        rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ)]; congr 1; push_cast; ring
      linarith
    have hnk : (n : ℝ) ^ ((k : ℝ) / 3) ≤ (2 : ℝ) ^ (((L : ℝ) + 1) * (d : ℝ)) := by
      have : 500 * (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) / 3) ≤
          500 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (((L : ℝ) + 1) * (d : ℝ)) := by
        have hnn : 0 ≤ ((2 : ℝ) ^ (L + 1) - 1) ^ d :=
          pow_nonneg (by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (L + 1) := one_le_pow₀ (by norm_num); linarith) d
        have : 225 * (k : ℝ) ^ 2 * ((2 : ℝ) ^ (L + 1) - 1) ^ d ≤
            500 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (((L : ℝ) + 1) * (d : ℝ)) := by nlinarith
        linarith
      exact le_of_mul_le_mul_left this hk2pos
    have hlg := hlog2 hnk
    have h12 : 12 * (d : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have h2dr : (2 : ℝ) ^ (12 * d) ≤ (n : ℝ) := by exact_mod_cast h2d
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos (by norm_num) _) h2dr
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
      exact_mod_cast this
    have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have h12k : 12 * (d : ℝ) ≤ (k : ℝ) * Real.logb 2 (n : ℝ) := by
      calc 12 * (d : ℝ) = 1 * (12 * (d : ℝ)) := by ring
        _ ≤ (k : ℝ) * Real.logb 2 (n : ℝ) :=
            mul_le_mul hkr h12 (by linarith) (by linarith)
    rw [show (1 / (4 * (d : ℝ))) * (k : ℝ) * Real.logb 2 (n : ℝ) =
      ((k : ℝ) * Real.logb 2 (n : ℝ)) / (4 * (d : ℝ)) by ring,
      div_le_iff₀ (by linarith)]
    nlinarith
  · intro T hT
    have hb := hT4.2.2.2.2.1 T hT
    have hnk : (n : ℝ) ^ ((k : ℝ) / 3) ≤ (2 : ℝ) ^ (T.depth : ℝ) := by
      rw [Real.rpow_natCast]
      have : 225 * (k : ℝ) ^ 2 * (2 : ℝ) ^ T.depth ≤
          500 * (k : ℝ) ^ 2 * (2 : ℝ) ^ T.depth :=
        mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg (by norm_num) _)
      exact le_of_mul_le_mul_left (by linarith) hk2pos
    exact hlog2 hnk
  · intro M₁ M₂ P hP
    have hb := hT4.2.2.2.2.2 M₁ M₂ P hP
    have : (4 * (k : ℝ) + 2) * (M₁ : ℝ) ≤ 500 * (k : ℝ) ^ 2 * (M₁ : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg M₁)
    exact le_of_mul_le_mul_left (by linarith) hk2pos
  · intro C Ω _ _ R hR
    have hgap : (1 / 2 : ℝ) ≤ 1 - 1 / 3 - 1 / (n : ℝ) ^ 2 := by
      have : 1 / (n : ℝ) ^ 2 ≤ 1 / 6 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hnpos) (by norm_num)]; nlinarith
      linarith
    have hb := hT5.2.1 C (1 / 3) Ω R (by linarith) hR
    have hcoef : 1 / (500 * (k : ℝ) ^ 2) ≤
        ((1 - 1 / 3 - 1 / (n : ℝ) ^ 2) / (11 * (k : ℝ))) ^ 2 := by
      have h1 : 1 / (22 * (k : ℝ)) ≤ (1 - 1 / 3 - 1 / (n : ℝ) ^ 2) / (11 * (k : ℝ)) := by
        rw [show 1 / (22 * (k : ℝ)) = (1 / 2 : ℝ) / (11 * (k : ℝ)) by ring]
        exact div_le_div_of_nonneg_right hgap (by linarith)
      have h2 := pow_le_pow_left₀ (div_nonneg (by norm_num) (by linarith)) h1 2
      have h3 : 1 / (500 * (k : ℝ) ^ 2) ≤ (1 / (22 * (k : ℝ))) ^ 2 := by
        rw [one_div_pow, show (22 * (k : ℝ)) ^ 2 = 484 * (k : ℝ) ^ 2 by ring]
        exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
      linarith
    have hnk : (n : ℝ) ^ ((k : ℝ) / 3) ≤ (2 : ℝ) ^ (C : ℝ) := by
      rw [Real.rpow_natCast]
      calc (n : ℝ) ^ ((k : ℝ) / 3)
          = 1 / (500 * (k : ℝ) ^ 2) * (500 * (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) / 3)) := by
              field_simp
        _ ≤ 1 / (500 * (k : ℝ) ^ 2) * (q / ρ) ^ (2 * k) :=
            mul_le_mul_of_nonneg_left hmain (le_of_lt (one_div_pos.mpr hk2pos))
        _ ≤ ((1 - 1 / 3 - 1 / (n : ℝ) ^ 2) / (11 * (k : ℝ))) ^ 2 * (q / ρ) ^ (2 * k) :=
            mul_le_mul_of_nonneg_right hcoef
              (le_trans (mul_nonneg hk2pos.le (Real.rpow_nonneg (le_of_lt hnpos) _)) hmain)
        _ ≤ (2 : ℝ) ^ C := hb
    exact hlog2 hnk
  · intro R hR
    have hb := hT5.2.2 R hR
    have : 225 * (k : ℝ) ^ 2 * (R : ℝ) ≤ 500 * (k : ℝ) ^ 2 * (R : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg R)
    exact le_of_mul_le_mul_left (by linarith) hk2pos

open scoped Classical in
/-- The High-girth Distance-`k` Conjecture (Kardes and Rossman, arXiv:2609.01759, Conjecture 6.6):
for every `d >= 2`, there exists `c > 0` such that for every `k >= 1` and all sufficiently large
`n`, there exists a finite connected `n`-regular simple graph `G` with girth strictly greater than
`2 * k` on which every `d`-round `L`-bit deterministic protocol solving the graph distance-`k`
relation satisfies `c * k * log_2 n <= L`. -/
theorem high_girth_distance_k_conjecture :
    ∀ d : ℕ, 2 ≤ d →
      ∃ c : ℝ, 0 < c ∧
        ∀ k : ℕ, 1 ≤ k →
          ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
            ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
              G.Connected ∧ G.IsRegularOfDegree n ∧ (2 * k : ℕ∞) < G.egirth ∧
              ∀ (L : ℕ) (P : GraphDistProtocol (Fin N) d L),
                SolvesGraphDist G k P →
                  c * (k : ℝ) * Real.logb 2 (n : ℝ) ≤ (L : ℝ) := by
  intro d hd
  have hdr : (0 : ℝ) < 4 * (d : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  refine ⟨1 / (4 * (d : ℝ)), one_div_pos.mpr hdr, fun k hk => ?_⟩
  obtain ⟨n₀, _, hn₀⟩ := high_girth_chopping_and_all_model_resolution k hk
  refine ⟨max n₀ (2 ^ (12 * d)), fun n hn => ?_⟩
  obtain ⟨N, G, hconn, hreg, hgirth, _, _, hprot, _, _, _, _⟩ :=
    hn₀ n (le_trans (le_max_left _ _) hn)
  exact ⟨N, G, hconn, hreg, hgirth, fun L P hP =>
    hprot d L P hd (le_trans (le_max_right _ _) hn) (Or.inl hP)⟩

section
open SimpleGraph SimpleGraph.Walk Finset Polynomial Function Submodule Module
open BinaryGraphProtocol (depth alternations rounds)
open Fintype (card_subtype_compl card_prod card_le_of_injective equivOfCardEq
 sum_prod_type sum_bool one_lt_card)
open List (isChain_cons_cons isChain_singleton getLast?_cons_cons mem_cons_of_mem nodup_cons
 ofFn mem_append)
open Nat (le_pow_clog clog pow_le_pow_right div_add_mod mod_lt mod_eq_of_lt mod_add_mod)
private def p4_j (v s : ℕ) : Bool := if v / 2 ^ s % 2 = 1 then true else false
private lemma p4_ai : ∀ m v, v < 2 ^ m →
 ∑ s ∈ range m, (if p4_j v s = true then 2 ^ s else 0) = v
 | 0,v,h=>by simp [show v = 0 by simp only [pow_zero] at h; omega]
 | m+1,v,h=>by
  rw [sum_range_succ',show ∑ s ∈ range m,(if p4_j v (s+1) = true then 2^(s+1) else 0) =
   2 * ∑ s ∈ range m,if p4_j (v / 2) s = true then 2^s else 0 by
   rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
   rw [show p4_j v (s+1) = p4_j (v / 2) s by
    simp only [p4_j,pow_succ',Nat.div_div_eq_div_mul,mul_comm 2],pow_succ']
   cases p4_j (v / 2) s <;> simp,p4_ai m _ (by rw [pow_succ'] at h; omega)]
  by_cases h0 : v % 2 = 1 <;>
   simp only [p4_j,pow_zero,Nat.div_one,h0,↓reduceIte,Bool.false_eq_true] <;> omega
section
variable {V : Type*} {G : SimpleGraph V}
section
variable (s : Bool) (f : V → ℕ)
private def p4_i : ℕ → ℕ → (ℕ → BinaryGraphProtocol V) → BinaryGraphProtocol V
 | 0,a,c=>c a
 | b+1,a,c=>(if s then BinaryGraphProtocol.alice else .bob) (fun v=>p4_j (f v) b)
  (p4_i b (2*a) c) (p4_i b (2*a+1) c)
private lemma p4_4 : ∀ b a (c : ℕ → BinaryGraphProtocol V) x y,
 f (if s then x else y) / 2 ^ b = a →
  (p4_i s f b a c).eval x y = (c (f (if s then x else y))).eval x y
 | 0,_,_,_,_,h=>by rw [pow_zero,Nat.div_one] at h; subst h; rfl
 | b+1,a,c,x,y,h=>by
  have : f (if s then x else y) / 2^b / 2 = a:=by rwa [Nat.div_div_eq_div_mul,← pow_succ]
  by_cases g : f (if s then x else y) / 2^b % 2 = 1
  · have:=p4_4 b (2*a+1) c x y (by omega)
    cases s <;> simp_all [p4_i,BinaryGraphProtocol.eval,p4_j]
  · have:=p4_4 b (2*a) c x y (by omega)
    cases s <;> simp_all [p4_i,BinaryGraphProtocol.eval,p4_j]
private lemma p4_O (b : ℕ) (c : ℕ → BinaryGraphProtocol V) (x y : V)
 (h : f (if s then x else y) < 2 ^ b) :
 (p4_i s f b 0 c).eval x y = (c (f (if s then x else y))).eval x y :=
 p4_4 s f b 0 c x y (Nat.div_eq_of_lt h)
private lemma p4_x : ∀ b a D (c : ℕ → BinaryGraphProtocol V),
 (∀ i, (c i).depth ≤ D) → (p4_i s f b a c).depth ≤ b + D
 | 0,a,_,_,h=>by simpa [p4_i] using h a
 | b+1,a,D,c,h=>by
  have:=p4_x b (2*a) D c h; have:=p4_x b (2*a+1) D c h
  cases s <;> simp only [p4_i,↓reduceIte,Bool.false_eq_true,depth] <;> omega
private lemma p4_w : ∀ b a r (c : ℕ → BinaryGraphProtocol V),
 (∀ i, (c i).alternations s ≤ r) → (p4_i s f b a c).alternations s ≤ r
 | 0,a,_,_,h=>h a
 | b+1,a,r,c,h=>by
  have l:=p4_w b (2*a) r c h; have u:=p4_w b (2*a+1) r c h
  cases s <;> exact max_le l u
end
private lemma p4_6 (s : Bool) (T : BinaryGraphProtocol V) :
 T.alternations (!s) ≤ 1 + T.alternations s := by
 cases T <;> cases s <;> simp [alternations] <;> omega
private lemma p4_ag (T : BinaryGraphProtocol V) : T.rounds ≤ 1 + T.alternations true := by
 cases T <;> simp [rounds]
private lemma p4_W {k M₁ M₂ : ℕ} (h₁ : 0 < M₁) (h₂ : 0 < M₂)
 (P : AsymTwoRoundProtocol V M₁ M₂) (hP : SolvesAsymTwoRound G k P) :
 ∃ T : BinaryGraphProtocol V, T.rounds ≤ 2 ∧
  T.depth ≤ clog 2 M₁ + clog 2 M₂ ∧ SolvesBinaryGraphDist G k T := by
 refine ⟨p4_i true (fun x=>(P.msgA x).1) (clog 2 M₁) 0 fun a =>
  let m : Fin M₁ := if h : a < M₁ then ⟨a,h⟩ else ⟨0,h₁⟩
  p4_i false (fun y=>(P.msgB y m).1) (clog 2 M₂) 0 fun c =>
   .leaf (fun x=>P.outA x (if h : c < M₂ then ⟨c,h⟩ else ⟨0,h₂⟩)) (P.outB · m),
  (p4_ag _).trans (Nat.add_le_add_left (p4_w true _ _ 0 1 _ fun _ =>
   (p4_6 false _).trans (Nat.add_le_add_left
    (p4_w false _ _ 0 0 _ fun _=>le_rfl) 1)) 1),
  p4_x true _ _ 0 _ _ fun _=>by simpa using p4_x false _ _ 0 0 _ fun _=>le_rfl,
  fun x y h => ?_⟩
 rw [p4_O true _ _ _ x y ((P.msgA x).2.trans_le (le_pow_clog (by omega) _))]
 simp only [↓reduceIte,dif_pos (P.msgA x).2]
 rw [p4_O false _ _ _ x y ((P.msgB y _).2.trans_le (le_pow_clog (by omega) _))]
 simpa [dif_pos (P.msgB y _).2,BinaryGraphProtocol.eval] using hP x y h
private lemma p4_1 : ∀ {a x : V} (q : G.Walk a x), 0 < q.length →
 ∃ z, G.Adj z x ∧ s(z, x) ∈ q.edges ∧ z ∈ q.support
 | _,_,.nil,h=>by simp at h
 | _,_,.cons h .nil,_=>⟨_,h,by simp,by simp⟩
 | _,_,.cons _ (.cons h q),_=>let ⟨z,a,b,c⟩:=p4_1 (.cons h q) (Nat.succ_pos _)
  ⟨z,a,mem_cons_of_mem _ b,mem_cons_of_mem _ c⟩
private def p4_c : ∀ {u v : V}, G.Walk u v → Prop
 | _,_,.nil | _,_,.cons _ .nil=>True
 | u,_,.cons _ (@Walk.cons _ _ _ z _ h r)=>z ≠ u ∧ p4_c (.cons h r)
private lemma p4_q {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
 p4_c (.cons h p) ↔ p4_c p ∧ (p.length = 0 ∨ p.getVert 1 ≠ u) := by
 cases p <;> simp [p4_c,and_comm]
private lemma p4_L : ∀ {u v : V} (p : G.Walk u v), p.IsPath → p4_c p
 | _,_,.nil,_ | _,_,.cons _ .nil,_=>trivial
 | _,_,.cons _ (.cons h r),hp =>
  ⟨fun e=>(nodup_cons.1 hp.support_nodup).1 (mem_cons_of_mem _
   (e ▸ start_mem_support r)),p4_L (.cons h r) hp.of_cons⟩
private lemma p4_ad [DecidableEq V] : ∀ {u v w : V} (h : G.Adj u v) (p : G.Walk v w) z
 (hz : z ∈ p.support), p4_c (.cons h p) → p4_c (.cons h (p.takeUntil z hz))
 | _,v,_,_,.nil,z,hz,_=>by
  have : z = v:=by simpa using hz
  subst this; simp [takeUntil,p4_c]
 | _,v,_,h,.cons h₂ r,z,hz,hp=>by
  by_cases hv : v = z
  · subst hv; simp [p4_c]
  · have hz' := (List.mem_cons.1 hz).resolve_left (Ne.symm hv)
    rw [show (Walk.cons h₂ r).takeUntil z hz = .cons h₂ (r.takeUntil z hz') by
     simp [takeUntil,hv]]
    exact ⟨hp.1,p4_ad h₂ r z hz' hp.2⟩
private lemma p4_ab : ∀ {u v : V} (p : G.Walk u v), p4_c p → ¬p.support.Nodup →
 ∃ (x : V) (c : G.Walk x x), c ≠ .nil ∧ p4_c c ∧ c.length ≤ p.length
 | _,_,.nil,_,h=>(h (by simp)).elim
 | u,_,.cons h q,hp,nD=>by
  classical
  by_cases hq : q.support.Nodup
  · have hu : u ∈ q.support:=by simpa [hq] using nD
    exact ⟨u,.cons h (q.takeUntil u hu),by simp,p4_ad h q u hu hp,
     Nat.add_le_add_right (q.length_takeUntil_le_length hu) 1⟩
  · obtain ⟨x,c,a,b,d⟩:=p4_ab q ((p4_q h q).1 hp).1 hq
    exact ⟨x,c,a,b,d.trans (Nat.le_succ _)⟩
private lemma p4_t : ∀ m {u : V} (w : G.Walk u u), w.length ≤ m → w ≠ .nil → p4_c w →
 G.egirth ≤ (w.length : ℕ∞)
 | 0,_,.nil,_,h,_ | _+1,_,.nil,_,h,_=>(h rfl).elim
 | 0,_,.cons _ _,hl,_,_=>by simp at hl
 | _+1,_,.cons h .nil,_,_,_=>(G.ne_of_adj h rfl).elim
 | m+1,_,.cons h₁ (.cons h₂ r),hl,_,nB=>by
  by_cases nD : (Walk.cons h₂ r).support.Nodup
  · rw [SimpleGraph.egirth]; refine iInf₂_le_of_le _ _ (iInf_le _ ((cons_isCycle_iff _ h₁).2
     ⟨IsPath.mk' nD,?_⟩))
    simp only [edges_cons,List.mem_cons,not_or,Sym2.eq_iff]
    exact ⟨⟨fun h=>G.ne_of_adj h₁ h.1,fun h=>nB.1 h.1.symm⟩,
     fun hm=>(nodup_cons.1 nD).1 (r.snd_mem_support_of_mem_edges hm)⟩
  · obtain ⟨x,c,a,b,d⟩:=p4_ab (.cons h₂ r) nB.2 nD
    exact (p4_t m c (by simp at hl d; omega) a b).trans (Nat.cast_le.2 (d.trans (Nat.le_succ _)))
private lemma p4_U : ∀ {u v4 a : V} (h₁ : G.Adj u v4) (p : G.Walk v4 a) {v5 b : V}
 (h₂ : G.Adj u v5) (q : G.Walk v5 b), p4_c (.cons h₁ p) → p4_c (.cons h₂ q) → v4 ≠ v5 →
 p4_c (p.reverse.append (.cons h₁.symm (.cons h₂ q)))
 | _,_,_,_,.nil,_,_,_,_,_,hq,h=>⟨h.symm,hq⟩
 | _,_,_,h₁,.cons h' p,_,_,h₂,q,hp,hq,h=>by
  rw [reverse_cons,← append_assoc,cons_append,Walk.nil_append]
  exact p4_U h' p h₁.symm (.cons h₂ q) hp.2 ⟨h.symm,hq⟩ hp.1
private lemma p4_G : ∀ {u v : V} (p : G.Walk u v), p4_c p → p4_c p.reverse
 | _,_,.nil,_ | _,_,.cons _ .nil,_=>trivial
 | _,_,.cons h₁ (.cons h₂ r),hp=>by
  rw [reverse_cons,reverse_cons,← append_assoc,cons_append,Walk.nil_append]
  exact p4_U h₂ r h₁.symm .nil hp.2 trivial hp.1
private lemma p4_u : ∀ {u v : V} (p q : G.Walk u v), p4_c p → p4_c q →
 ((p.length + q.length : ℕ) : ℕ∞) < G.egirth → p = q
 | _,_,.nil,.nil,_,_,_=>rfl
 | _,_,.nil,.cons h q,_,hq,hl =>
  (not_lt_of_ge (p4_t _ (.cons h q) le_rfl (by simp) hq) (by simpa using hl)).elim
 | _,_,.cons h p,.nil,hp,_,hl =>
  (not_lt_of_ge (p4_t _ (.cons h p) le_rfl (by simp) hp) (by simpa using hl)).elim
 | _,_,.cons (v:=v4) h₁ p,.cons (v:=v5) h₂ q,hp,hq,hl=>by
  by_cases hv : v4 = v5
  · subst hv; exact congrArg _ (p4_u p q ((p4_q h₁ p).1 hp).1
     ((p4_q h₂ q).1 hq).1 (lt_trans (by exact_mod_cast (by omega :
      p.length+q.length < p.length+1+(q.length+1))) hl))
  · let w:=p.reverse.append (.cons h₁.symm (.cons h₂ q))
    have hw : w.length = p.length+1+(q.length+1):=by
     simp only [w,Walk.length_append,length_reverse,length_cons]; omega
    exact (not_lt_of_ge (by
     simpa [hw] using p4_t _ w le_rfl (fun e=>by simp [e] at hw)
      (p4_U h₁ p h₂ q hp hq hv)) hl).elim
private lemma p4_7 {k : ℕ} (hg : (2 * k : ℕ∞) < G.egirth) {u v : V} (p : G.Walk u v)
 (hp : p4_c p) (hl : p.length ≤ k) : G.edist u v = p.length := by
 classical
 refine le_antisymm (edist_le p) (not_lt.1 fun h => ?_)
 obtain ⟨q,hq⟩:=exists_walk_of_edist_ne_top (ne_top_of_lt h)
 have hql:=q.length_bypass_le_length.trans_lt (Nat.cast_lt.1 (hq ▸ h))
 exact (p4_u p q.bypass hp (p4_L _ q.bypass_isPath)
  (lt_trans (by exact_mod_cast (by omega : p.length+q.bypass.length < 2*k)) hg) ▸ hql).false
private lemma p4_S {k : ℕ} (hg : (2 * k : ℕ∞) < G.egirth) {u v : V} (p : G.Walk u v)
 (hp : p4_c p) (hl : p.length ≤ k) : G.dist u v = p.length := by
 rw [SimpleGraph.dist,p4_7 hg p hp hl,ENat.toNat_natCast]
private lemma p4_T {u v : V} {m : ℕ} (hm : 1 ≤ m) (hd : G.dist u v = m) :
 G.edist u v = m := by
 rw [← hd,SimpleGraph.dist,ENat.natCast_toNat fun h=>by simp [SimpleGraph.dist,h] at hd; omega]
private lemma p4_Z {u v : V} {m : ℕ} (he : G.edist u v = m) :
 ∃ p : G.Walk u v, p4_c p ∧ p.length = m := by
 classical
 obtain ⟨p,hp⟩:=exists_walk_of_edist_eq_coe he
 exact ⟨p.bypass,p4_L _ p.bypass_isPath,
  le_antisymm (p.length_bypass_le_length.trans hp.le) (Nat.cast_le.1 (he ▸ edist_le p.bypass))⟩
private lemma p4_ac {u w v : V} {m : ℕ} (hw : G.Adj u w) (hu : G.dist u v = m + 1)
 (hd : G.dist w v = m) : ∃ q : G.Walk w v, p4_c (.cons hw q) ∧ q.length = m := by
 classical
 obtain ⟨p,_⟩:=p4_Z (p4_T (by omega) hu)
 obtain ⟨r,hr⟩:=Reachable.exists_walk_length_eq_dist ⟨.cons hw.symm p⟩
 have hl:=le_antisymm (r.length_bypass_le_length.trans (hr.trans hd).le) (hd ▸ dist_le r.bypass)
 refine ⟨r.bypass,(p4_q hw _).2 ⟨p4_L _ r.bypass_isPath,?_⟩,hl⟩
 cases hq : r.bypass with
 | nil=>exact Or.inl rfl
 | cons _ q =>
  refine Or.inr fun e => ?_
  simp only [hq,getVert_cons_succ,getVert_zero,length_cons] at e hl
  have : G.dist u v ≤ q.length:=e ▸ dist_le q; omega
open scoped Classical in
private noncomputable def p4_f [Fintype V] {n : ℕ} (hr : G.IsRegularOfDegree n) (x : V) :
 Fin n ≃ { z // G.Adj x z } :=
 equivOfCardEq (by
  rw [Fintype.card_fin,Fintype.card_subtype,← hr x,← card_neighborFinset_eq_degree]
  congr 1; ext; simp)
private lemma p4_n {n : ℕ} {a : Fin n} {w : List (Fin n)} (h : (a :: w).IsChain (· ≠ ·)) :
 w.IsChain (· ≠ ·) := by cases w <;> simp_all [isChain_cons_cons]
private def p4_k {n : ℕ} (a : Fin n) : ℕ → Finset (List (Fin n))
 | 0=>{[a]}
 | m+1=>(p4_k a m).biUnion fun w=>(univ.erase (w.headD a)).image (· :: w)
private lemma p4_m {n : ℕ} (a : Fin n) : ∀ m, (p4_k a m).card = (n - 1) ^ m ∧
 ∀ w, w ∈ p4_k a m ↔ w.IsChain (· ≠ ·) ∧ w.length = m + 1 ∧ w.getLast? = some a
 | 0=>⟨by simp [p4_k],fun w=>⟨fun e=>by simp [mem_singleton.1 e],
  fun ⟨_,l,g⟩=>by rcases w with _ | ⟨_,_ | _⟩ <;> simp_all [p4_k]⟩⟩
 | m+1=>by
  obtain ⟨hc,hm⟩:=p4_m a m
  refine ⟨by
   rw [p4_k,card_biUnion fun _ _ _ _ h=>disjoint_left.2 fun _ p q=>by
    obtain ⟨_,_,rfl⟩:=mem_image.1 p; obtain ⟨_,_,e⟩:=mem_image.1 q
    exact h (List.cons.inj e).2.symm,sum_congr rfl fun w _=>(card_image_of_injective _
     fun _ _ e=>(List.cons.inj e).1).trans
     (by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]),
    sum_const,hc,smul_eq_mul,pow_succ],fun w => ?_⟩
  simp only [p4_k,mem_biUnion,mem_image,mem_erase,mem_univ,and_true]
  refine ⟨fun ⟨u,hu,b,hb,e⟩ => ?_,fun ⟨c1,c2,c3⟩ => ?_⟩
  · obtain ⟨c1,c2,c3⟩:=(hm u).1 hu; rcases u with _ | ⟨_,_⟩; · simp at c2
    subst e; exact ⟨isChain_cons_cons.2 ⟨hb,c1⟩,by simp [c2],by rwa [getLast?_cons_cons]⟩
  · rcases w with _ | ⟨b,_ | ⟨c,r⟩⟩ <;> simp only [List.length_cons,List.length_nil] at c2
    · omega
    · omega
    · obtain ⟨bc,cr⟩:=isChain_cons_cons.1 c1
      exact ⟨c :: r,(hm _).2 ⟨cr,by simp only [List.length_cons]; omega,
       by rwa [getLast?_cons_cons] at c3⟩,b,bc,rfl⟩
private lemma p4_B {n : ℕ} (j : ℕ) :
 ((univ : Finset (Fin n)).biUnion (p4_k · j)).card = n * (n - 1) ^ j ∧
 ∀ w, w ∈ (univ : Finset (Fin n)).biUnion (p4_k · j) ↔ w.IsChain (· ≠ ·) ∧ w.length = j + 1 :=
 ⟨by rw [card_biUnion fun a _ b _ h=>disjoint_left.2 fun w p q=>h (Option.some.inj
  ((((p4_m a j).2 w).1 p).2.2.symm.trans (((p4_m b j).2 w).1 q).2.2))]
     simp [fun a=>(p4_m a j).1],
  fun w=>by
   simp only [mem_biUnion,mem_univ,true_and]; simp_rw [(p4_m _ j).2]
   exact ⟨fun ⟨_,a,b,_⟩=>⟨a,b⟩,fun ⟨a,b⟩ =>
    let ⟨c,hc⟩:=Option.ne_none_iff_exists'.1 (List.getLast?_eq_none_iff.not.2
     fun e=>by simp [e] at b)
    ⟨c,a,b,hc⟩⟩⟩
private lemma p4_ah {v u4 u5 x4 x5 : V} {h₁ : G.Adj u4 x4} {p4 : G.Walk x4 v}
 {h₂ : G.Adj u5 x5} {p5 : G.Walk x5 v}
 (e : (⟨u4, .cons h₁ p4⟩ : Σ u, G.Walk u v) = ⟨u5, .cons h₂ p5⟩) :
 (⟨x4, p4⟩ : Σ u, G.Walk u v) = ⟨x5, p5⟩ := by cases e; rfl
section
variable [Fintype V] {n : ℕ}
open scoped Classical in
private noncomputable def p4_v (hr : G.IsRegularOfDegree n) {u p : V} (h : G.Adj u p)
 (a : Fin n) : { b : Fin n // b ≠ a } ≃ { z : V // G.Adj u z ∧ z ≠ p } :=
 equivOfCardEq (by
  rw [card_subtype_compl,Fintype.card_fin,Fintype.card_unique,Fintype.card_subtype,
   show (univ.filter fun z=>G.Adj u z ∧ z ≠ p) = (G.neighborFinset u).erase p by
    ext; simp [and_comm],card_erase_of_mem (by simp [h]),card_neighborFinset_eq_degree,hr u])
open scoped Classical in
private noncomputable def p4_b (hr : G.IsRegularOfDegree n) (v : V) :
 ∀ w : List (Fin n), w.IsChain (· ≠ ·) →
  { s : Σ u, G.Walk u v // p4_c s.2 ∧ s.2.length = w.length }
 | [],_=>⟨⟨v,.nil⟩,trivial,rfl⟩
 | [a],_=>let z:=p4_f hr v a; ⟨⟨z.1,.cons z.2.symm .nil⟩,trivial,rfl⟩
 | b :: a :: r,hw=>match p4_b hr v (a :: r) (isChain_cons_cons.1 hw).2 with
  | ⟨⟨_,.nil⟩,_,hl⟩=>(by simp at hl : False).elim
  | ⟨⟨_,.cons h q⟩,nb,hl⟩=>let z:=p4_v hr h a ⟨b,(isChain_cons_cons.1 hw).1⟩
   ⟨⟨z.1,.cons z.2.1.symm (.cons h q)⟩,⟨z.2.2.symm,nb⟩,by simp [hl]⟩
open scoped Classical in
private lemma p4_D (hr : G.IsRegularOfDegree n) (v : V) (a : Fin n) (w : List (Fin n))
 (hw : (a :: w).IsChain (· ≠ ·)) :
 ∃ h, (p4_b hr v (a :: w) hw).1.2 = .cons h (p4_b hr v w (p4_n hw)).1.2 := by
 cases w with
 | nil=>exact ⟨(p4_f hr v a).2.symm,rfl⟩
 | cons c r =>
  suffices ∀ s,p4_b hr v (c :: r) (p4_n hw) = s →
   ∃ h,(p4_b hr v (a :: c :: r) hw).1.2 = .cons h s.1.2 from this _ rfl
  rintro ⟨⟨_,_ | ⟨e,q⟩⟩,_,hl⟩ hs; · simp at hl
  exact (by rintro _ rfl; exact ⟨_,rfl⟩ : ∀ t : Σ x,G.Walk x v,
   t = ⟨_,.cons (p4_v hr e c ⟨a,(isChain_cons_cons.1 hw).1⟩).2.1.symm (.cons e q)⟩ →
   ∃ h,t.2 = .cons h (.cons e q)) _ (by rw [p4_b,hs])
open scoped Classical in
private lemma p4_Q (hr : G.IsRegularOfDegree n) (v : V) :
 ∀ w4 h₁ w5 h₂, (p4_b hr v w4 h₁).1 = (p4_b hr v w5 h₂).1 → w4 = w5
 | [],_,[],_,_=>rfl
 | [_],_,[_],_,e=>by rw [(p4_f hr v).injective (Subtype.ext (congrArg Sigma.fst e))]
 | b4 :: a4 :: r4,h₁,b5 :: a5 :: r5,h₂,e=>by
  let ⟨e4,c4⟩:=p4_D hr v b4 (a4 :: r4) h₁; let ⟨e5,c5⟩:=p4_D hr v b5 (a5 :: r5) h₂
  rcases List.cons.inj (p4_Q hr v _ _ _ _
   (p4_ah (h₁ := e4) (h₂ := e5) (by rwa [← c4,← c5]))) with ⟨rfl,rfl⟩
  suffices ∀ s,p4_b hr v (a4 :: r4) (isChain_cons_cons.1 h₁).2 = s →
   p4_b hr v (a4 :: r4) (isChain_cons_cons.1 h₂).2 = s → b4 = b5 by rw [this _ rfl rfl]
  rintro ⟨⟨_,_ | ⟨e7,q⟩⟩,nb,hl⟩ s4 s5; · simp at hl
  have g b h (s : p4_b hr v (a4 :: r4) (isChain_cons_cons.1 h).2 = ⟨⟨_,.cons e7 q⟩,nb,hl⟩) :
   (p4_b hr v (b :: a4 :: r4) h).1.1 = (p4_v hr e7 a4 ⟨b,(isChain_cons_cons.1 h).1⟩).1:=by
   rw [p4_b,s]
  exact congrArg Subtype.val ((p4_v hr e7 a4).injective
   (Subtype.ext ((g b4 h₁ s4).symm.trans ((congrArg Sigma.fst e).trans (g b5 h₂ s5)))))
 | [],h₁,_ :: _,h₂,e | _ :: _,h₁,[],h₂,e
 | [_],h₁,_ :: _ :: _,h₂,e | _ :: _ :: _,h₁,[_],h₂,e=>by
  have l4:=(p4_b hr v _ h₁).2.2; have l5:=(p4_b hr v _ h₂).2.2
  rw [e] at l4; simp only [List.length_cons,List.length_nil] at l4 l5; omega
open scoped Classical in
private lemma p4_R (hr : G.IsRegularOfDegree n) (v : V) :
 ∀ {u} (p : G.Walk u v), p4_c p → ∃ w hw, (p4_b hr v w hw).1 = ⟨u, p⟩
 | _,.nil,_=>⟨[],.nil,rfl⟩
 | u,.cons h .nil,_=>let a:=(p4_f hr v).symm ⟨u,h.symm⟩
  ⟨[a],isChain_singleton a,by
   change (⟨(p4_f hr v a).1,.cons (p4_f hr v a).2.symm .nil⟩ : Σ x,G.Walk x v) = _
   rw [Equiv.apply_symm_apply]⟩
 | u,.cons h₁ (.cons h₂ r),nb=>by
  obtain ⟨_ | ⟨a,t⟩,ht,he⟩:=p4_R hr v (.cons h₂ r) nb.2
  · have:=(p4_b hr v [] ht).2.2; rw [he] at this; simp at this
  · let b:=(p4_v hr h₂ a).symm ⟨u,h₁.symm,nb.1.symm⟩
    refine ⟨b.1 :: a :: t,isChain_cons_cons.2 ⟨b.2,ht⟩,?_⟩
    suffices ∀ s,p4_b hr v (a :: t) ht = s → s.1 = ⟨_,.cons h₂ r⟩ →
     (p4_b hr v (b.1 :: a :: t) _).1 = ⟨u,.cons h₁ (.cons h₂ r)⟩ from this _ rfl he
    rintro ⟨⟨_,_ | ⟨_,_⟩⟩,_,hl⟩ hs sE; · simp at hl
    simp only [p4_b,hs]; cases sE
    change (⟨(p4_v hr h₂ a b).1,.cons (p4_v hr h₂ a b).2.1.symm _⟩ : Σ x,G.Walk x v) = _
    rw [Equiv.apply_symm_apply]
open scoped Classical in
private lemma p4_Y (hr : G.IsRegularOfDegree n) (v : V) :
 ∀ w hw a, w.getLast? = some a → (p4_b hr v w hw).1.2.reverse.getVert 1 = (p4_f hr v a).1
 | [],_,_,h=>by simp at h
 | [_],_,_,h=>by cases h; rfl
 | b :: c :: r,hw,a,h=>by
  rw [getLast?_cons_cons] at h; let ⟨e,he⟩:=p4_D hr v b (c :: r) hw
  cases r with
  | nil=>cases h; rw [he]; rfl
  | cons d r =>
   rw [he,reverse_cons,getVert_append,
    if_pos (by rw [length_reverse,(p4_b hr v (c :: d :: r) _).2.2]; simp),
    p4_Y hr v (c :: d :: r) _ a h]
open scoped Classical in
private noncomputable def p4_s (hr : G.IsRegularOfDegree n) (x : V) (w : List (Fin n)) : V :=
 if h : w.IsChain (· ≠ ·) then (p4_b hr x w h).1.1 else x
end
private lemma p4_z {d L : ℕ} (P : GraphDistProtocol V d L) (x y : V) : ∀ r (hr : r ≤ d),
 protocolTranscript P x y r = ofFn fun i : Fin r =>
  P.send ⟨i.1, i.2.trans_le hr⟩ (if i.1 % 2 = 0 then x else y) (protocolTranscript P x y i.1)
 | 0,_=>rfl
 | r+1,hr=>by
  rw [List.ofFn_succ',List.concat_eq_append]
  simp [protocolTranscript,dif_pos (Nat.lt_of_succ_le hr),p4_z P x y r (Nat.le_of_succ_le hr)]
end

open scoped Classical in
/-- One-round impossibility together with matching distance-`2 * k` greedy ball-coloring upper
bounds in two-round asymmetric, two-round binary, and general `d`-round (`d >= 2`) alternating
protocols matching `Theta((k / d) * log_2 n)` on every finite `n`-regular simple graph of girth
strictly above `2 * k`. -/
theorem matching_ball_coloring_upper_bounds
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (n k : ℕ)
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hreg : G.IsRegularOfDegree n) (hgirth : (2 * k : ℕ∞) < G.egirth) :
    (∀ (L : ℕ) (P : GraphDistProtocol V 1 L), ¬ SolvesGraphDist G k P) ∧
    (1 + n * (Finset.range (2 * k)).sum (fun j => (n - 1) ^ j) ≤
        2 * n * (n - 1) ^ (2 * k - 1) ∧
      ∃ P : AsymTwoRoundProtocol V
        (1 + n * (Finset.range (2 * k)).sum (fun j => (n - 1) ^ j)) n,
        SolvesAsymTwoRound G k P) ∧
    (∃ T : BinaryGraphProtocol V,
      T.rounds ≤ 2 ∧ T.depth ≤ (2 * k + 1) * Nat.clog 2 n + 1 ∧ SolvesBinaryGraphDist G k T) ∧
    (∀ d : ℕ, 2 ≤ d →
      ∃ (L : ℕ) (P : GraphDistProtocol V d L),
        L ≤ (10 * k * Nat.clog 2 n) / d + 1 ∧ SolvesGraphDist G k P) := by
 let M:=1+n * ∑ j ∈ range (2*k),(n - 1)^j
 let K:=2*k*clog 2 n
 have mR : M ≤ 2*n*(n - 1)^(2*k - 1):=by
  let rec g : ∀ m,1 ≤ m → ∑ j ∈ range m,(n - 1)^j+1 ≤ 2*(n - 1)^(m - 1)
   | 0,h=>by omega
   | 1,_=>by norm_num
   | m+2,_=>by
    have h1:=g (m+1) (by omega)
    have:=Nat.mul_le_mul_right ((n - 1)^m) (by omega : 2 ≤ n - 1)
    rw [sum_range_succ,show m+2 - 1 = m+1 from rfl,pow_succ']
    rw [show m+1 - 1 = m from rfl] at h1; omega
  have:=Nat.mul_le_mul_left n (g (2*k) (by omega)); dsimp [M]; nlinarith
 have m2 : M ≤ 2^(K+1):=(mR.trans ((Nat.mul_le_mul_left _
  (Nat.pow_le_pow_left (by omega : n - 1 ≤ n) _)).trans (show 2*n*n^(2*k - 1) ≤
   2*(2^clog 2 n)^(2*k) by
    rw [mul_assoc,← pow_succ',show 2*k - 1+1 = 2*k by omega]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (le_pow_clog (by omega) n) _)))).trans_eq
  (by dsimp [K]; rw [pow_succ',← pow_mul,mul_comm _ (2*k)])
 have dG x : (univ.filter fun z=>z ≠ x ∧ G.edist x z ≤ ((2*k : ℕ) : ℕ∞)).card < M :=
  lt_of_le_of_lt ((card_le_card (t:=(range (2*k)).biUnion fun j =>
   univ.filter fun z=>G.edist z x = ((j+1 : ℕ) : ℕ∞)) fun z hz=>by
    obtain ⟨_,ne,le⟩:=mem_filter.1 hz
    lift G.edist x z to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) le with d hd
    have : d ≠ 0 ∧ d ≤ 2*k :=
     ⟨fun e=>ne (edist_eq_zero_iff.1 (by rw [← hd,e]; rfl)).symm,Nat.cast_le.1 le⟩
    exact mem_biUnion.2 ⟨d - 1,mem_range.2 (by omega),mem_filter.2 ⟨mem_univ _,by
     rw [SimpleGraph.edist_comm,← hd]; exact congrArg Nat.cast (by omega)⟩⟩).trans
   (card_biUnion_le.trans ((sum_le_sum (g:=(n*(n - 1) ^ ·)) fun j _ =>
    (card_le_card (t:=(univ.biUnion (p4_k · j)).image (p4_s hreg x)) fun z hz=>by
     obtain ⟨p,hp,hl⟩:=p4_Z (mem_filter.1 hz).2
     obtain ⟨w,hw,he⟩:=p4_R hreg x p hp
     have wl:=(p4_b hreg x w hw).2.2; rw [he,hl] at wl
     exact mem_image.2 ⟨w,((p4_B j).2 w).2 ⟨hw,wl.symm⟩,by
      simp [p4_s,dif_pos hw,he]⟩).trans
     (card_image_le.trans (p4_B j).1.le)).trans_eq (mul_sum ..).symm))) (by dsimp [M]; omega)
 have cL (S : Finset V) : ∃ c : V → Fin M,
  ∀ x ∈ S,∀ y ∈ S,x ≠ y → G.edist x y ≤ ((2*k : ℕ) : ℕ∞) → c x ≠ c y:=by
  induction S using Finset.induction_on with
  | empty=>exact ⟨fun x=>⟨0,pos_of_gt (dG x)⟩,by simp⟩
  | insert v S _ ih =>
   obtain ⟨c,hc⟩:=ih
   obtain ⟨l,_,hl⟩:=exists_mem_notMem_of_card_lt_card (t:=univ)
    (s:=(S.filter fun z=>z ≠ v ∧ G.edist v z ≤ ((2*k : ℕ) : ℕ∞)).image c)
    (by
     rw [card_univ,Fintype.card_fin]; exact card_image_le.trans_lt
      ((card_le_card (filter_subset_filter _ (subset_univ S))).trans_lt (dG v)))
   refine ⟨update c v l,fun x hx y hy ne d => ?_⟩
   by_cases xv : x = v <;> by_cases yv : y = v
   · exact (ne (xv.trans yv.symm)).elim
   · subst xv; simpa [yv] using fun e =>
      hl (mem_image.2 ⟨y,mem_filter.2 ⟨mem_of_mem_insert_of_ne hy yv,yv,d⟩,e.symm⟩)
   · subst yv; simpa [xv] using fun e=>hl (mem_image.2 ⟨x,
      mem_filter.2 ⟨mem_of_mem_insert_of_ne hx xv,xv,by rwa [SimpleGraph.edist_comm]⟩,e⟩)
   · simp only [update_of_ne xv,update_of_ne yv]
     exact hc x (mem_of_mem_insert_of_ne hx xv) y (mem_of_mem_insert_of_ne hy yv) ne d
 obtain ⟨c,hc⟩:=cL univ
 have sT x y : ∃ x',G.Adj x x' ∧ (G.dist x y = k → G.dist x' y = k - 1) :=
  if hd : G.dist x y = k then by
   obtain ⟨_ | ⟨h₁,p⟩,hp,hl⟩:=p4_Z (p4_T hk hd)
   · simp only [Walk.length_nil] at hl; omega
   simp only [length_cons] at hl
   exact ⟨_,h₁,fun _=>(p4_S hgirth p ((p4_q h₁ p).1 hp).1 (by omega)).trans
    (by omega)⟩
  else ⟨_,(p4_f hreg x ⟨0,by omega⟩).2,fun h=>(hd h).elim⟩
 let Q : AsymTwoRoundProtocol V M n :=
  ⟨c,fun y m=>if h : ∃ x,G.dist x y = k ∧ c x = m then
   (p4_f hreg h.choose).symm ⟨_,(sT h.choose y).choose_spec.1⟩ else ⟨0,by omega⟩,
   fun x m=>(p4_f hreg x m).1,fun y m=>if h : ∃ x,G.dist x y = k ∧ c x = m then
    (sT y h.choose).choose else y⟩
 have hQ : SolvesAsymTwoRound G k Q:=fun x y xY=>by
  have hx : ∃ z,G.dist z y = k ∧ c z = c x:=⟨x,xY,rfl⟩
  have he : hx.choose = x:=of_not_not fun ne=>hc _ (mem_univ _) x (mem_univ _) ne
   (SimpleGraph.edist_triangle.trans (by
    rw [p4_T hk hx.choose_spec.1,SimpleGraph.edist_comm (u:=y),p4_T hk xY]
    exact_mod_cast (by omega : k+k ≤ 2*k))) hx.choose_spec.2
  dsimp only [Q,IsValidDistOutput]; simp only [dif_pos hx]
  rw [(by rintro _ rfl; simp : ∀ z,z = x → (p4_f hreg x ((p4_f hreg z).symm
   ⟨_,(sT z y).choose_spec.1⟩)).1 = (sT x y).choose) _ he,he]
  exact ⟨(sT x y).choose_spec.1,(sT x y).choose_spec.2 xY,(sT y x).choose_spec.1,
   (sT y x).choose_spec.2 (by rwa [SimpleGraph.dist_comm])⟩
 refine ⟨fun L P hs => ?_,⟨mR,Q,hQ⟩,?_,fun d hd => ?_⟩
 · obtain ⟨x⟩ := ‹Nonempty V›; let tr:=[P.send ⟨0,by omega⟩ x []]
   obtain ⟨x4,hx₁,nE⟩:=exists_mem_ne (s:=G.neighborFinset x)
    (by rw [card_neighborFinset_eq_degree,hreg x]; omega) (P.outA x tr)
   let a:=(p4_f hreg x).symm ⟨x4,(mem_neighborFinset G ..).1 hx₁⟩
   obtain ⟨w,hw⟩:=card_pos.1 (by rw [(p4_m a (k - 1)).1]; exact Nat.pow_pos (by omega))
   obtain ⟨wc,wl,wg⟩:=((p4_m a _).2 w).1 hw
   let r:=p4_b hreg x w wc; let p:=r.1.2.reverse
   have nb:=p4_G _ r.2.1
   have pl : p.length = k:=by simp only [p,length_reverse,r.2.2,wl]; omega
   obtain ⟨ha,hdt,_⟩:=hs x r.1.1 ((p4_S hgirth p nb pl.le).trans pl)
   rw [show protocolTranscript P x r.1.1 1 = tr by simp [protocolTranscript,tr]] at ha hdt
   obtain ⟨q,hq,ql⟩:=p4_ac ha (by rw [p4_S hgirth p nb pl.le]; omega) hdt
   have:=congrArg (·.getVert 1) (p4_u p (.cons ha q) nb hq (lt_of_le_of_lt
    (by simp only [pl,length_cons,ql]; exact_mod_cast (by omega : k+(k - 1+1) ≤ 2*k))
    hgirth))
   rw [p4_Y hreg x w wc a wg,Equiv.apply_symm_apply] at this; exact nE (by simpa using this)
 · obtain ⟨T,hr,hd,hs⟩:=p4_W (by simp [M]) (by omega) Q hQ
   have:=(Nat.clog_le_iff_le_pow (by omega)).2 m2
   exact ⟨T,hr,hd.trans (by rw [add_mul,one_mul]; dsimp [K] at this; omega),hs⟩
 · let a:=(d+2) / 4
   let L:=K / a+1
   have ha : 1 ≤ a ∧ d ≤ 5*a ∧ 4*a ≤ d+2:=⟨by omega,by omega,by omega⟩
   have hL : 0 < L:=Nat.succ_pos _
   have cQ : K+1 ≤ a*L:=by
    have:=div_add_mod K a; have:=mod_lt K ha.1
    rw [show a*L = a*(K / a)+a from mul_add_one a _]; omega
   let dE (f : ℕ → ℕ) (tr : List (List Bool)) := ∑ s ∈ range (a*L),
    if (tr[f (s / L)]?.map (·.getD (s % L) false)).getD false = true then 2^s else 0
   let tF {m} (hm : 0 < m) (v : ℕ) : Fin m:=if h : v < m then ⟨v,h⟩ else ⟨0,hm⟩
   let eN (v j : ℕ):=ofFn fun i : Fin L=>p4_j v (j*L+i.1)
   let P : GraphDistProtocol V d L :=
    ⟨fun t v tr=>if t.1 % 2 = 0 then (if t.1 / 2 < a then eN (Q.msgA v).1 (t.1 / 2) else [])
     else if a ≤ (t.1+1) / 2 ∧ (t.1+1) / 2 < 2*a then
      eN (Q.msgB v (tF (by simp [M]) (dE (2 * ·) tr))).1 ((t.1+1) / 2 - a) else [],
     fun _ _ _=>by split_ifs <;> simp [eN,L],
     fun x tr=>Q.outA x (tF (by omega) (dE (fun j=>2*(a+j) - 1) tr)),
     fun y tr=>Q.outB y (tF (by simp [M]) (dE (2 * ·) tr))⟩
   have dC {m} (hm : 0 < m) (f : ℕ → ℕ) (tr : List (List Bool)) (v : Fin m)
    (hv : m ≤ 2^(a*L)) (hf : ∀ j < a,tr[f j]? = some (eN v.1 j)) :
    tF hm (dE f tr) = v:=(congrArg (tF hm) ((sum_congr rfl fun s hs=>by
    rw [hf _ ((Nat.div_lt_iff_lt_mul hL).2 (mem_range.1 hs))]
    simp only [eN,Option.map_some,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
     dif_pos (mod_lt s hL),Option.getD_some,mul_comm _ L,div_add_mod]).trans
    (p4_ai _ _ (v.2.trans_le hv)))).trans (dif_pos v.2)
   have dA (x y : V) r (hr : 2*a - 1 ≤ r) (hrd : r ≤ d) :=
    dC (by simp [M]) (2 * ·) (protocolTranscript P x y r) (Q.msgA x)
     (m2.trans (pow_le_pow_right (by omega) cQ)) fun j hj=>by
     rw [p4_z P x y r hrd,List.getElem?_ofFn,dif_pos (by omega)]; dsimp only [P]
     rw [if_pos (Nat.mul_mod_right 2 j),if_pos (Nat.mul_mod_right 2 j),
      Nat.mul_div_right _ (by omega : 0 < 2),if_pos hj]
   refine ⟨L,P,Nat.add_le_add_right ((Nat.le_div_iff_mul_le (by omega)).2
    ((Nat.mul_le_mul_left _ ha.2.1).trans (by
     have:=Nat.mul_div_le K a; dsimp [K] at *; linarith))) 1,fun x y h => ?_⟩
   have hA:=dA x y d (by omega) le_rfl
   have hB:=dC (by omega) (fun j=>2*(a+j) - 1) (protocolTranscript P x y d)
    (Q.msgB y (Q.msgA x)) ((le_pow_clog (by omega) n).trans (pow_le_pow_right (by omega)
     ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2*k)).trans (by dsimp [K] at cQ; omega))))
    fun j hj=>by
     have:=ha.2.2
     have t : 2*(a+j) - 1 < d ∧ (2*(a+j) - 1) % 2 ≠ 0 ∧
      (2*(a+j) - 1+1) / 2 = a+j ∧ 2*a - 1 ≤ 2*(a+j) - 1:=by omega
     rw [p4_z P x y d le_rfl,List.getElem?_ofFn,dif_pos t.1]; dsimp only [P]
     rw [if_neg t.2.1,if_neg t.2.1,if_pos ⟨by omega,by omega⟩,t.2.2.1,
      add_tsub_cancel_left,dA x y _ t.2.2.2 t.1.le]
   dsimp only [P,IsValidDistOutput]; rw [hA,hB]; exact hQ x y h
section
variable {V : Type*}
open scoped Classical in
private noncomputable def p4_g :
 BinaryGraphProtocol V → Finset V → Finset V → List (Finset V × Finset V)
 | .leaf _ _,A,B=>[(A,B)]
 | .alice f l r,A,B =>
  p4_g l (A.filter (f · = false)) B ++ p4_g r (A.filter (f · = true)) B
 | .bob f l r,A,B =>
  p4_g l A (B.filter (f · = false)) ++ p4_g r A (B.filter (f · = true))
private lemma p4_H : ∀ (T : BinaryGraphProtocol V) A B, (p4_g T A B).length ≤ 2 ^ T.depth
 | .leaf _ _,_,_=>by simp [p4_g,depth]
 | .alice f l r,A,B=>by
  simp only [p4_g,List.length_append,depth,pow_add,pow_one]
  linarith [(p4_H l (A.filter (f · = false)) B).trans
   (pow_le_pow_right (by omega) (le_max_left _ r.depth)),
   (p4_H r (A.filter (f · = true)) B).trans
   (pow_le_pow_right (by omega) (le_max_right l.depth _))]
 | .bob f l r,A,B=>by
  simp only [p4_g,List.length_append,depth,pow_add,pow_one]
  linarith [(p4_H l A (B.filter (f · = false))).trans
   (pow_le_pow_right (by omega) (le_max_left _ r.depth)),
   (p4_H r A (B.filter (f · = true))).trans
   (pow_le_pow_right (by omega) (le_max_right l.depth _))]
private lemma p4_P :
 ∀ (T : BinaryGraphProtocol V) A B R, R ∈ p4_g T A B → R.1 ⊆ A ∧ R.2 ⊆ B
 | .leaf _ _,_,_,_,h=>List.mem_singleton.1 h ▸ ⟨Subset.rfl,Subset.rfl⟩
 | .alice _ l r,_,_,_,h=>(mem_append.1 h).elim
  (fun h=>let s:=p4_P l _ _ _ h; ⟨s.1.trans (filter_subset ..),s.2⟩)
  (fun h=>let s:=p4_P r _ _ _ h; ⟨s.1.trans (filter_subset ..),s.2⟩)
 | .bob _ l r,_,_,_,h=>(mem_append.1 h).elim
  (fun h=>let s:=p4_P l _ _ _ h; ⟨s.1,s.2.trans (filter_subset ..)⟩)
  (fun h=>let s:=p4_P r _ _ _ h; ⟨s.1,s.2.trans (filter_subset ..)⟩)
private lemma p4_y (p : V × V → Prop) [DecidablePred p] : ∀ (T : BinaryGraphProtocol V) A B,
 ((p4_g T A B).map fun R => ((R.1 ×ˢ R.2).filter p).card).sum = ((A ×ˢ B).filter p).card
 | .leaf _ _,_,_=>by simp [p4_g]
 | .alice f l r,_,_=>by
  classical
  simp only [p4_g,List.map_append,List.sum_append,p4_y p l,p4_y p r]
  rw [← card_union_of_disjoint (disjoint_left.2 fun _ a b=>by simp_all)]
  congr 1; ext ⟨x,_⟩; simp only [mem_union,mem_filter,mem_product]; cases f x <;> tauto
 | .bob f l r,_,_=>by
  classical
  simp only [p4_g,List.map_append,List.sum_append,p4_y p l,p4_y p r]
  rw [← card_union_of_disjoint (disjoint_left.2 fun _ a b=>by simp_all)]
  congr 1; ext ⟨_,y⟩; simp only [mem_union,mem_filter,mem_product]; cases f y <;> tauto
private lemma p4_aa {G : SimpleGraph V} {k : ℕ} (ha : ∀ v, ∃ w, G.Adj v w) {A B : Finset V}
 (oA oB : V → V)
 (hs : ∀ x ∈ A, ∀ y ∈ B, G.dist x y = k → IsValidDistOutput G k x y (oA x) (oB y)) :
 IsTerminalRect G k A B :=
 ⟨fun x hx=>if h : ∃ y ∈ B,G.dist x y = k then let ⟨y,hy,d⟩:=h
  ⟨oA x,(hs x hx y hy d).1,fun y hy d=>(hs x hx y hy d).2.1⟩
  else let ⟨w,hw⟩:=ha x; ⟨w,hw,fun y hy d=>(h ⟨y,hy,d⟩).elim⟩,
  fun y hy=>if h : ∃ x ∈ A,G.dist x y = k then let ⟨x,hx,d⟩:=h
   ⟨oB y,(hs x hx y hy d).2.2.1,fun x hx d=>(hs x hx y hy d).2.2.2⟩
   else let ⟨w,hw⟩:=ha y; ⟨w,hw,fun x hx d=>(h ⟨x,hx,d⟩).elim⟩⟩
private lemma p4_I {G : SimpleGraph V} {k : ℕ} (ha : ∀ v, ∃ w, G.Adj v w) :
 ∀ (T : BinaryGraphProtocol V) A B,
  (∀ x ∈ A, ∀ y ∈ B, G.dist x y = k → IsValidDistOutput G k x y (T.eval x y).1 (T.eval x y).2) →
  ∀ R ∈ p4_g T A B, IsTerminalRect G k R.1 R.2
 | .leaf oA oB,_,_,hs,_,hR=>List.mem_singleton.1 hR ▸ p4_aa ha oA oB hs
 | .alice _ l r,_,B,hs,R,hR=>(mem_append.1 hR).elim
  (p4_I ha l _ B (fun x hx y hy d=>by
   simpa [BinaryGraphProtocol.eval,(mem_filter.1 hx).2] using hs x (mem_filter.1 hx).1 y hy d) R)
  (p4_I ha r _ B (fun x hx y hy d=>by
   simpa [BinaryGraphProtocol.eval,(mem_filter.1 hx).2] using hs x (mem_filter.1 hx).1 y hy d) R)
 | .bob _ l r,A,_,hs,R,hR=>(mem_append.1 hR).elim
  (p4_I ha l A _ (fun x hx y hy d=>by
   simpa [BinaryGraphProtocol.eval,(mem_filter.1 hy).2] using hs x hx y (mem_filter.1 hy).1 d) R)
  (p4_I ha r A _ (fun x hx y hy d=>by
   simpa [BinaryGraphProtocol.eval,(mem_filter.1 hy).2] using hs x hx y (mem_filter.1 hy).1 d) R)
end
private lemma p4_X {α : Type*} {G : SimpleGraph (Bool × α)} (hf : ∀ {u v}, G.Adj u v → u.1 ≠ v.1) :
 ∀ {u v} (p : G.Walk u v), p.length % 2 = 0 ↔ u.1 = v.1
 | _,_,.nil=>by simp
 | ⟨a,_⟩,⟨c,_⟩,.cons (v:=⟨b,_⟩) h q=>by
  have hn:=hf h; rw [length_cons,show (q.length+1) % 2 = 0 ↔ ¬q.length % 2 = 0 by omega,
   p4_X hf q]; cases a <;> cases b <;> cases c <;> simp at hn ⊢
private def p4_d {F : Type*} (a b c : F) : Fin 3 → F | 0 => a | 1 => b | 2 => c
section
variable {F : Type*} [Field F]
private def p4_a (u v : Fin 3 → F) : F := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
private lemma p4_l (u v : Fin 3 → F) : p4_a u v = p4_a v u := by simp only [p4_a]; ring
private lemma p4_e (a b : Bool × ProjPlaneCoord F) :
 (projPlaneIncidenceGraph F).Adj a b ↔ a.1 ≠ b.1 ∧ p4_a a.2.1 b.2.1 = 0 :=
 ⟨fun ⟨_,h⟩=>h.elim id fun ⟨c,d⟩=>⟨c.symm,by simp only [p4_a]; linear_combination d⟩,
  fun ⟨c,d⟩=>⟨fun e=>c (congrArg Prod.fst e),Or.inl ⟨c,d⟩⟩⟩
open scoped Classical in
private lemma p4_ae [Fintype F] :
 Fintype.card (ProjPlaneCoord F) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
 let f : (F × F) ⊕ F ⊕ Unit → ProjPlaneCoord F
  | .inl (x,y)=>⟨p4_d 1 x y,Or.inl rfl⟩
  | .inr (.inl z)=>⟨p4_d 0 1 z,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  | .inr (.inr ())=>⟨p4_d 0 0 1,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩
 rw [← Fintype.card_congr ⟨f,fun v=>if v.1 0 = 1 then .inl (v.1 1,v.1 2) else
  if v.1 1 = 1 then .inr (.inl (v.1 2)) else .inr (.inr ()),
  by rintro (⟨_,_⟩ | _ | ⟨⟩) <;> simp [f,p4_d],fun ⟨v,hv⟩=>by
   rcases hv with h0 | ⟨h0,h1⟩ | ⟨h0,h1,h2⟩ <;>
    (simp only [f,h0,zero_ne_one,↓reduceIte]; try simp only [h1,↓reduceIte]) <;>
    ext i <;> fin_cases i <;> simp_all [p4_d]⟩]
 simp only [Fintype.card_sum,card_prod,Fintype.card_unique]; ring
private lemma p4_af {v : Fin 3 → F} (hv : v ≠ 0) :
 ∃ (p : ProjPlaneCoord F) (c : F), c ≠ 0 ∧ p.1 = fun i => c * v i := by
 by_cases h0 : v 0 ≠ 0
 · exact ⟨⟨_,Or.inl (inv_mul_cancel₀ h0)⟩,(v 0)⁻¹,inv_ne_zero h0,rfl⟩
 · by_cases h1 : v 1 ≠ 0
   · exact ⟨⟨_,Or.inr (Or.inl ⟨by simp [not_not.1 h0],inv_mul_cancel₀ h1⟩)⟩,
      (v 1)⁻¹,inv_ne_zero h1,rfl⟩
   · have h2 : v 2 ≠ 0:=fun h2=>hv (funext fun i=>by fin_cases i <;> simp_all)
     exact ⟨⟨_,Or.inr (Or.inr ⟨by simp [not_not.1 h0],by simp [not_not.1 h1],
      inv_mul_cancel₀ h2⟩)⟩,(v 2)⁻¹,inv_ne_zero h2,rfl⟩
private lemma p4_N {p q : ProjPlaneCoord F} {c : F} (h : ∀ i, p.1 i = c * q.1 i) :
 p = q ∧ c = 1 := by
 have hc : c = 1:=by
  rcases p.2 with _ | ⟨_,_⟩ | ⟨_,_,_⟩ <;> rcases q.2 with _ | ⟨_,_⟩ | ⟨_,_,_⟩ <;>
   have:=h 0 <;> have:=h 1 <;> have:=h 2 <;> simp_all
 exact ⟨Subtype.ext (funext fun i=>by rw [h i,hc,one_mul]),hc⟩
private lemma p4_o {p q : ProjPlaneCoord F} (nE : p ≠ q) :
 ∃! l : ProjPlaneCoord F, p4_a p.1 l.1 = 0 ∧ p4_a q.1 l.1 = 0 := by
 let w:=p4_d (p.1 1*q.1 2 - p.1 2*q.1 1)
  (p.1 2*q.1 0 - p.1 0*q.1 2) (p.1 0*q.1 1 - p.1 1*q.1 0)
 have hw : w ≠ 0:=fun h0=>nE (by
  have c0:=congrFun h0 0; have c1:=congrFun h0 1; have c2:=congrFun h0 2
  simp only [w,p4_d,Pi.zero_apply] at c0 c1 c2
  rcases q.2 with h | ⟨o9,l9⟩ | ⟨o9,l9,w9⟩
  · refine (p4_N (c:=p.1 0) fun i => ?_).1
    fin_cases i
    exacts [by simp [h],by dsimp; rw [h] at c2; linear_combination -c2,
     by dsimp; rw [h] at c1; linear_combination c1]
  · refine (p4_N (c:=p.1 1) fun i => ?_).1
    fin_cases i
    exacts [by dsimp; simp_all,by simp [l9],by dsimp; rw [l9] at c0; linear_combination -c0]
  · exact (p4_N (c:=p.1 2) fun i=>by fin_cases i <;> dsimp <;> simp_all).1)
 obtain ⟨l7,c,c0,hc⟩:=p4_af hw
 refine ⟨l7,⟨by simp only [p4_a,hc,w,p4_d]; ring,
  by simp only [p4_a,hc,w,p4_d]; ring⟩,fun l ⟨h1,h2⟩ => ?_⟩
 obtain ⟨j,hj⟩ : ∃ j,w j ≠ 0:=by by_contra h; push Not at h; exact hw (funext h)
 refine (p4_N (c:=l.1 j*(c*w j)⁻¹) fun i => ?_).1
 rw [congrFun hc i]; field_simp [hj,c0]; simp only [p4_a] at h1 h2
 have e : l.1 i*w j = w i*l.1 j:=by
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,w,p4_d]
  exacts [by ring,by linear_combination p.1 2*h2 - q.1 2*h1,
   by linear_combination q.1 1*h1 - p.1 1*h2,by linear_combination q.1 2*h1 - p.1 2*h2,
   by ring,by linear_combination p.1 0*h2 - q.1 0*h1,
   by linear_combination p.1 1*h2 - q.1 1*h1,by linear_combination q.1 0*h1 - p.1 0*h2,
   by ring]
 linear_combination e
open scoped Classical in
private lemma p4_V [Fintype F] (l : ProjPlaneCoord F) :
 (univ.filter fun p : ProjPlaneCoord F => p4_a p.1 l.1 = 0).card = Fintype.card F + 1 := by
 let q:=Fintype.card F; have hq : 2 ≤ q:=one_lt_card
 let S:=univ.filter fun p : ProjPlaneCoord F=>p4_a p.1 l.1 = 0
 let H:=univ.filter fun v : Fin 3 → F=>p4_a v l.1 = 0
 have hH : H.card = q^2:=by
  have f (g : F × F → Fin 3 → F) (hg : Injective g) (hm : ∀ v,p4_a v l.1 = 0 ↔ ∃ x,g x = v) :
   H.card = q^2:=by
   rw [show H = univ.image g by ext; simp [H,hm],card_image_of_injective _ hg]; simp [q,sq]
  rcases l.2 with h | ⟨h0,h⟩ | ⟨h0,h1,h⟩
  · exact f (fun x=>p4_d (-(x.1*l.1 1+x.2*l.1 2)) x.1 x.2)
     (fun _ _ e=>Prod.ext (congrFun e 1) (congrFun e 2)) fun v =>
     ⟨fun d=>⟨(v 1,v 2),funext fun i=>by
      fin_cases i; exacts [by
       simp only [p4_a,h,mul_one] at d; dsimp [p4_d]
       linear_combination -d,rfl,rfl]⟩,
      fun ⟨_,e⟩=>by simp only [← e,p4_a,p4_d,h]; ring⟩
  · exact f (fun x=>p4_d x.1 (-(x.2*l.1 2)) x.2)
     (fun _ _ e=>Prod.ext (congrFun e 0) (congrFun e 2)) fun v =>
     ⟨fun d=>⟨(v 0,v 2),funext fun i=>by
      fin_cases i; exacts [rfl,by
       simp only [p4_a,h0,h,mul_zero,mul_one] at d; dsimp [p4_d]
       linear_combination -d,rfl]⟩,
      fun ⟨_,e⟩=>by simp only [← e,p4_a,p4_d,h0,h]; ring⟩
  · exact f (fun x=>p4_d x.1 x.2 0) (fun _ _ e=>Prod.ext (congrFun e 0) (congrFun e 1))
     fun v=>⟨fun d=>⟨(v 0,v 1),funext fun i=>by
      fin_cases i <;> simp_all [p4_a,p4_d]⟩,
      fun ⟨_,e⟩=>by simp [← e,p4_a,p4_d,h0,h1]⟩
 have hE : H.erase 0 = (S ×ˢ univ.erase (0 : F)).image fun x=>x.2 • x.1.1:=by
  ext v; simp only [H,S,mem_erase,mem_filter,mem_univ,true_and,and_true,mem_image,
   mem_product,Prod.exists]
  refine ⟨fun ⟨hv,d⟩ => ?_,fun ⟨p,c,⟨d,hc⟩,e⟩ => ?_⟩
  · obtain ⟨p,c,hc,hp⟩:=p4_af hv
    exact ⟨p,c⁻¹,⟨by simp only [p4_a,hp] at d ⊢; linear_combination c*d,
     inv_ne_zero hc⟩,funext fun i=>by simp [hp,inv_mul_cancel_left₀ hc]⟩
  · subst e; exact ⟨fun e=>by
     rcases p.2 with h | ⟨_,h⟩ | ⟨_,_,h⟩
     exacts [hc (by simpa [h] using congrFun e 0),hc (by simpa [h] using congrFun e 1),
      hc (by simpa [h] using congrFun e 2)],
     by simp only [p4_a,Pi.smul_apply,smul_eq_mul] at d ⊢; linear_combination c*d⟩
 have hc:=congrArg card hE
 rw [card_erase_of_mem (mem_filter.2 ⟨mem_univ _,by simp [p4_a]⟩),hH,
  card_image_of_injOn fun x m y _ e=>by
  have hc : x.2 ≠ 0:=(mem_erase.1 (mem_product.1 m).2).1
  obtain ⟨hp,g⟩:=p4_N (p:=x.1) (q:=y.1) (c:=x.2⁻¹ * y.2) fun i=>by
   simpa [mul_assoc,inv_mul_cancel_left₀ hc] using
    congrFun (congrArg (x.2⁻¹ • ·) (e : x.2 • x.1.1 = y.2 • y.1.1)) i
  exact Prod.ext hp (mul_left_cancel₀ (inv_ne_zero hc) (by rw [inv_mul_cancel₀ hc,g])),
  card_product,card_erase_of_mem (mem_univ _),card_univ] at hc
 exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1)
  (hc.symm.trans (by zify [show 1 ≤ q by omega,show 1 ≤ q^2 by nlinarith]; ring))
private lemma p4_M (b : Bool) (p q : ProjPlaneCoord F) :
 (projPlaneIncidenceGraph F).dist (b, p) (b, q) = 2 ↔ p ≠ q := by
 refine ⟨fun h e=>by simp [e] at h,fun h => ?_⟩
 obtain ⟨l,⟨h1,h2⟩,_⟩:=p4_o h
 let w : (projPlaneIncidenceGraph F).Walk (b,p) (b,q) :=
  .cons ((p4_e (b,p) (!b,l)).2 ⟨by simp,h1⟩)
   (.cons ((p4_e (!b,l) (b,q)).2 ⟨by simp,by rwa [p4_l]⟩) .nil)
 have : (projPlaneIncidenceGraph F).dist (b,p) (b,q) ≤ 2:=dist_le w
 have : (projPlaneIncidenceGraph F).dist (b,p) (b,q) ≠ 0:=fun e =>
  h (Prod.mk.inj ((Reachable.dist_eq_zero_iff ⟨w⟩).1 e)).2
 have : (projPlaneIncidenceGraph F).dist (b,p) (b,q) ≠ 1:=fun e =>
  ((p4_e ..).1 (dist_eq_one_iff_adj.1 e)).1 rfl
 omega
private lemma p4_2 [Fintype F] (b : Bool) (A B : Finset (Bool × ProjPlaneCoord F))
 (hA : ∀ x ∈ A, x.1 = b) (hB : ∀ y ∈ B, y.1 = b)
 (ht : IsTerminalRect (projPlaneIncidenceGraph F) 2 A B) :
 A.card * B.card ≤ (Fintype.card F + 1) ^ 2 := by
 classical
 let q:=Fintype.card F; have hq : 2 ≤ q:=one_lt_card
 let G:=projPlaneIncidenceGraph F
 have hs (X Y : Finset (Bool × ProjPlaneCoord F)) (hX : ∀ x ∈ X,x.1 = b) (hY : ∀ y ∈ Y,y.1 = b)
  (h2 : 1 < Y.card) (hr : ∀ x ∈ X,∃ x',G.Adj x x' ∧ ∀ y ∈ Y,G.dist x y = 2 → G.dist x' y = 1) :
  X.card ≤ q+1:=by
  obtain ⟨y4,hy₁,y5,hy₂,nE⟩:=one_lt_card.1 h2
  obtain ⟨l,⟨l1,l2⟩,hu⟩:=p4_o (p:=y4.2) (q:=y5.2)
   fun e=>nE (Prod.ext ((hY _ hy₁).trans (hY _ hy₂).symm) e)
  refine (card_le_card (t:=(univ.filter fun p : ProjPlaneCoord F =>
   p4_a p.1 l.1 = 0).image (b,·)) fun x hx=>mem_image.2 ⟨x.2,mem_filter.2 ⟨mem_univ _,?_⟩,
    Prod.ext (hX x hx).symm rfl⟩).trans (card_image_le.trans (p4_V l).le)
  by_cases e1 : x.2 = y4.2; · exact e1 ▸ l1
  by_cases e2 : x.2 = y5.2; · exact e2 ▸ l2
  obtain ⟨x',hx',s9⟩:=hr x hx
  have d y (hy : y ∈ Y) (he : x.2 ≠ y.2) : p4_a y.2.1 x'.2.1 = 0:=by
   rw [p4_l]; exact ((p4_e ..).1 (dist_eq_one_iff_adj.1 (s9 y hy
    (by rw [show x = (b,x.2) from Prod.ext (hX x hx) rfl,
     show y = (b,y.2) from Prod.ext (hY y hy) rfl]; exact (p4_M b ..).2 he)))).2
  exact hu x'.2 ⟨d y4 hy₁ e1,d y5 hy₂ e2⟩ ▸ ((p4_e ..).1 hx').2
 have uB (X : Finset (Bool × ProjPlaneCoord F)) (hX : ∀ x ∈ X,x.1 = b) :
  X.card ≤ q^2+q+1 :=
  (card_le_card (t:=univ.image (b,·)) fun x hx =>
   mem_image.2 ⟨x.2,mem_univ _,Prod.ext (hX x hx).symm rfl⟩).trans
   (card_image_le.trans (by rw [card_univ,p4_ae]))
 by_cases A2 : 1 < A.card <;> by_cases B2 : 1 < B.card
 · rw [sq]; exact Nat.mul_le_mul (hs A B hA hB B2 ht.1) (hs B A hB hA A2 fun y hy =>
    let ⟨y',a,c⟩:=ht.2 y hy; ⟨y',a,fun x hx d=>c x hx (by rwa [SimpleGraph.dist_comm])⟩)
 · have:=uB A hA; rcases (by omega : B.card = 0 ∨ B.card = 1) with h | h <;> rw [h] <;> nlinarith
 · have:=uB B hB; rcases (by omega : A.card = 0 ∨ A.card = 1) with h | h <;> rw [h] <;> nlinarith
 · nlinarith
end

open scoped Classical in
/-- Exact distance-`2` communication and chopping benchmark on the projective-plane incidence graph
`projPlaneIncidenceGraph F` over any finite field `F` of order `q`: vertex count `2 * (q^2 + q +
1)`, `(q + 1)`-regularity, exact girth `6`, exact nontrivial singular value `sqrt q`, extremal
point-side terminal area `(q + 1) ^ 2`, exact optimal asymmetric two-round message sizes `(q^2 + q
+ 1, q + 1)`, and constant-free chopping and binary protocol tree bounds. -/
theorem projective_plane_exact_benchmark (F : Type*) [Field F] [Fintype F] :
    let q : ℕ := Fintype.card F
    let G := projPlaneIncidenceGraph F
    Fintype.card (Bool × ProjPlaneCoord F) = 2 * (q ^ 2 + q + 1) ∧
    G.Connected ∧ G.IsRegularOfDegree (q + 1) ∧ G.egirth = 6 ∧
    (∀ v : Bool × ProjPlaneCoord F → ℝ,
      Finset.univ.sum (fun p : ProjPlaneCoord F => v (false, p)) = 0 →
      Finset.univ.sum (fun l : ProjPlaneCoord F => v (true, l)) = 0 →
        Finset.univ.sum (fun u => ((graphAdjMatrix G).mulVec v u) ^ 2) =
          (q : ℝ) * Finset.univ.sum (fun u => v u ^ 2)) ∧
    (∀ A B : Finset (Bool × ProjPlaneCoord F),
      (∀ x ∈ A, x.1 = false) → (∀ y ∈ B, y.1 = false) → IsTerminalRect G 2 A B →
        A.card * B.card ≤ (q + 1) ^ 2) ∧
    (∃ A B : Finset (Bool × ProjPlaneCoord F),
      (∀ x ∈ A, x.1 = false) ∧ (∀ y ∈ B, y.1 = false) ∧
        IsTerminalRect G 2 A B ∧ A.card * B.card = (q + 1) ^ 2) ∧
    (∃ P : AsymTwoRoundProtocol (Bool × ProjPlaneCoord F) (q ^ 2 + q + 1) (q + 1),
      SolvesAsymTwoRound G 2 P) ∧
    (∀ (M₁ M₂ : ℕ) (P : AsymTwoRoundProtocol (Bool × ProjPlaneCoord F) M₁ M₂),
      SolvesAsymTwoRound G 2 P → q ^ 2 + q + 1 ≤ M₁ ∧ q + 1 ≤ M₂) ∧
    (∀ d m : ℕ, GraphDistChop G 2 d m Finset.univ Finset.univ → q ^ 2 < m ^ d) ∧
    (∀ T : BinaryGraphProtocol (Bool × ProjPlaneCoord F), SolvesBinaryGraphDist G 2 T →
      2 * Real.logb 2 (q : ℝ) < (T.depth : ℝ)) ∧
    (∃ T : BinaryGraphProtocol (Bool × ProjPlaneCoord F),
      T.rounds ≤ 2 ∧
      T.depth ≤ Nat.clog 2 (q ^ 2 + q + 1) + Nat.clog 2 (q + 1) ∧
      SolvesBinaryGraphDist G 2 T) := by
 intro q G; let C:=ProjPlaneCoord F
 have hq : 2 ≤ q:=one_lt_card
 have cP : Fintype.card C = q^2+q+1:=p4_ae
 have cV : Fintype.card (Bool × C) = 2*(q^2+q+1):=by
  rw [card_prod,Fintype.card_bool,cP]
 let e7 : C:=⟨p4_d 1 0 0,Or.inl rfl⟩
 let e4 : C:=⟨p4_d 0 1 0,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
 let e5 : C:=⟨p4_d 0 0 1,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩
 have hreg : G.IsRegularOfDegree (q+1):=fun ⟨b,u⟩=>by
  rw [← card_neighborFinset_eq_degree,show G.neighborFinset (b,u) =
   (univ.filter fun p=>p4_a p.1 u.1 = 0).image (!b,·) by
   ext ⟨b',_⟩; cases b <;> cases b' <;> simp [G,p4_e,p4_l],
   card_image_of_injective _ fun _ _ h=>(Prod.mk.inj h).2,p4_V]
 have aj (b : Bool) {x y : C} (h : p4_a x.1 y.1 = 0) : G.Adj (b,x) (!b,y) :=
  (p4_e ..).2 ⟨by simp,h⟩
 have sR (b : Bool) (p4 p5 : C) : G.Reachable (b,p4) (b,p5) :=
  if h : p4 = p5 then h ▸ .rfl else let ⟨_,⟨a,c⟩,_⟩:=p4_o h
   ⟨.cons (aj b a) (.cons (by simpa using aj (!b) (by rwa [p4_l])) .nil)⟩
 have hK : G.Connected :=
  { preconnected:=fun u v =>
     let r : ∀ w,G.Reachable (false,e7) w
      | (false,p)=>sR false e7 p
      | (true,p)=>((sR false e7 e4).trans
       ⟨.cons (aj false (by simp [p4_a,e7,e4,p4_d])) .nil⟩).trans (sR true e7 p)
     (r u).symm.trans (r v)
    nonempty:=⟨(false,e7)⟩ }
 have eV {u v} (p : G.Walk u v):=p4_X (fun h=>((p4_e ..).1 h).1) p
 let eC : C ≃ Fin (q^2+q+1):=equivOfCardEq (by simp [cP])
 let mD (b : Bool) (p4 p5 : C) :=
  if h : p4 ≠ p5 then (!b,(p4_o h).choose) else (p4_f hreg (b,p4) ⟨0,by omega⟩).1
 have hM b p4 p5 : G.Adj (b,p4) (mD b p4 p5) ∧ (p4 ≠ p5 → G.Adj (mD b p4 p5) (b,p5)):=by
  dsimp only [mD]; split_ifs with h
  · obtain ⟨a,c⟩:=(p4_o h).choose_spec.1
    exact ⟨aj b a,fun _=>(p4_e (!b,_) (b,p5)).2 ⟨by simp,by rwa [p4_l]⟩⟩
  · exact ⟨(p4_f hreg (b,p4) ⟨0,by omega⟩).2,fun h' => (h h').elim⟩
 let PA : AsymTwoRoundProtocol (Bool × C) (q^2+q+1) (q+1) :=
  ⟨fun x=>eC x.2,fun y m=>(p4_f hreg (y.1,eC.symm m)).symm ⟨_,(hM y.1 _ y.2).1⟩,
   fun x m=>(p4_f hreg x m).1,fun y m=>mD y.1 (eC.symm m) y.2⟩
 have hPA : SolvesAsymTwoRound G 2 PA:=fun ⟨bx,px⟩ ⟨bY,py⟩ xY=>by
  obtain ⟨w,hw⟩:=(hK.preconnected (bx,px) (bY,py)).exists_walk_length_eq_dist
  obtain rfl : bx = bY:=(eV w).1 (by simp [hw,xY])
  have nE:=(p4_M bx px py).1 xY
  dsimp only [PA,IsValidDistOutput]
  rw [(by rintro _ rfl; simp : ∀ p',p' = px → (p4_f hreg (bx,px) ((p4_f hreg
   (bx,p')).symm ⟨_,(hM bx p' py).1⟩)).1 = mD bx px py) _ (eC.symm_apply_apply px),
   eC.symm_apply_apply]
  exact ⟨(hM bx px py).1,dist_eq_one_iff_adj.2 ((hM bx px py).2 nE),
   ((hM bx px py).2 nE).symm,dist_eq_one_iff_adj.2 (hM bx px py).1.symm⟩
 let sd (b : Bool) : Finset (Bool × C):=univ.filter (·.1 = b)
 have sD b : (sd b).card = q^2+q+1:=by
  rw [show sd b = univ.image (b,·) by ext ⟨_,_⟩; simp [sd,eq_comm],
   card_image_of_injective _ fun _ _ h=>(Prod.mk.inj h).2,card_univ,cP]
 refine ⟨cV,hK,hreg,le_antisymm ?_ ?_,fun v hf ht => ?_,p4_2 false,?_,⟨PA,hPA⟩,
  fun M₁ M₂ P hP=>⟨?_,?_⟩,?_,fun T hT => ?_,p4_W (by nlinarith) (by omega) PA hPA⟩
 · have o1 : p4_a e7.1 e4.1 = 0:=by simp [p4_a,e7,e4,p4_d]
   have o2 : p4_a e4.1 e5.1 = 0:=by simp [p4_a,e4,e5,p4_d]
   have o3 : p4_a e5.1 e7.1 = 0:=by simp [p4_a,e5,e7,p4_d]
   have ne {x y : C} i (h : x.1 i ≠ y.1 i) {b : Bool} : (b,x) ≠ (b,y) :=
    fun e=>h (congrFun (congrArg (Subtype.val ∘ Prod.snd) e) i)
   exact p4_t 6 (.cons (aj false o1) (.cons (aj true o2) (.cons (aj false o3)
    (.cons (aj true o1) (.cons (aj false o2) (.cons (aj true o3) .nil)))))) le_rfl (by simp)
    ⟨ne 2 (by simp [e5,e7,p4_d]),ne 1 (by simp [e7,e4,p4_d]),
     ne 1 (by simp [e4,e5,p4_d]),ne 2 (by simp [e5,e7,p4_d]),
     ne 0 (by simp [e7,e4,p4_d]),trivial⟩
 · rw [SimpleGraph.egirth]; refine le_iInf₂ fun u w=>le_iInf fun hw=>not_lt.1 fun lT => ?_
   have h4 : w.length = 4:=by
    have:=hw.three_le_length; have:=(eV w).2 rfl
    have : w.length < 6:=by exact_mod_cast lT
    omega
   rcases w with _ | ⟨h1,_ | ⟨h2,_ | ⟨h3,_ | ⟨h9,_ | _⟩⟩⟩⟩ <;>
    simp only [length_cons,Walk.length_nil] at h4 <;> try omega
   rename_i u4 u5 u6
   have nD:=((cons_isCycle_iff _ h1).1 hw).1.support_nodup
   simp only [support_cons,support_nil,nodup_cons,List.mem_cons,List.not_mem_nil,
    or_false,not_or] at nD
   have bn {a b c : Bool} (g1 : a ≠ b) (g2 : b ≠ c) : a = c:=by
    cases a <;> cases b <;> cases c <;> trivial
   obtain ⟨_,_,hu⟩:=p4_o (p:=u.2) (q:=u5.2) fun e =>
    nD.2.1.2 (Prod.ext (bn ((p4_e ..).1 h1).1 ((p4_e ..).1 h2).1) e).symm
   exact nD.1.2.1 (Prod.ext (bn ((p4_e ..).1 h1).1.symm ((p4_e ..).1 h9).1.symm)
    ((hu u4.2 ⟨((p4_e ..).1 h1).2,((p4_e ..).1 h2.symm).2⟩).trans
     (hu u6.2 ⟨((p4_e ..).1 h9.symm).2,((p4_e ..).1 h3).2⟩).symm))
 · have hh (b : Bool) (hb : ∑ l,v (!b,l) = 0) :
    ∑ p,((graphAdjMatrix G).mulVec v (b,p))^2 = q * ∑ l,v (!b,l)^2:=by
    have mV p : (graphAdjMatrix G).mulVec v (b,p) =
     ∑ l,if p4_a p.1 l.1 = 0 then v (!b,l) else 0:=by
     simp only [Matrix.mulVec,dotProduct,graphAdjMatrix,sum_prod_type,
      sum_bool,G,p4_e]; cases b <;> simp [ite_mul]
    have hi (l4 l5 : C) : ((univ.filter fun p : C=>p4_a p.1 l4.1 = 0 ∧
     p4_a p.1 l5.1 = 0).card : ℝ) = if l4 = l5 then (q : ℝ)+1 else 1:=by
     by_cases h : l4 = l5; · subst h; simpa using congrArg (Nat.cast (R := ℝ)) (p4_V l4)
     obtain ⟨p7,hp,hu⟩:=p4_o h
     rw [if_neg h,show (univ.filter fun p : C =>
      p4_a p.1 l4.1 = 0 ∧ p4_a p.1 l5.1 = 0) = {p7} by
       ext p; simpa [p4_l p.1] using ⟨hu p,fun e=>e ▸ hp⟩]; simp
    trans ∑ l4,∑ l5,v (!b,l4)*v (!b,l5)*if l4 = l5 then (q : ℝ)+1 else 1
    · simp_rw [mV,sq,sum_mul,mul_sum,ite_mul,mul_ite,mul_zero,zero_mul]
      rw [sum_comm]; refine sum_congr rfl fun l4 _=>sum_comm.trans (sum_congr rfl fun l5 _ =>
       (sum_congr rfl fun p _=>show _ = if p4_a p.1 l4.1 = 0 ∧ p4_a p.1 l5.1 = 0 then
        v (!b,l4)*v (!b,l5) else 0 by
        by_cases a : p4_a p.1 l4.1 = 0 <;> by_cases c : p4_a p.1 l5.1 = 0 <;>
         simp [a,c]).trans ?_)
      rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,hi l4 l5,mul_comm,mul_ite]
    · trans ∑ l4,((q : ℝ)*v (!b,l4)^2+v (!b,l4) * ∑ l5,v (!b,l5))
      · refine sum_congr rfl fun l4 _ => ?_
        have g l5 : v (!b,l4)*v (!b,l5)*(if l4 = l5 then (q : ℝ)+1 else 1) =
         (if l4 = l5 then q*v (!b,l4)^2 else 0)+v (!b,l4)*v (!b,l5):=by
         by_cases h : l4 = l5; exacts [by simp only [h,↓reduceIte]; ring,by simp [h]]
        simp [g,sum_add_distrib,← mul_sum]
      · simp [← mul_sum,hb]
   simp only [sum_prod_type,sum_bool,hh false ht,hh true hf,
    Bool.not_false,Bool.not_true]; ring
 · let A:=G.neighborFinset (true,e7)
   have hf x (hx : x ∈ A) :=
    Bool.eq_false_iff.2 ((p4_e ..).1 ((mem_neighborFinset G ..).1 hx)).1.symm
   exact ⟨A,A,hf,hf,⟨fun _ hx=>⟨(true,e7),((mem_neighborFinset G ..).1 hx).symm,
    fun _ hy _=>dist_eq_one_iff_adj.2 ((mem_neighborFinset G ..).1 hy)⟩,fun _ hy =>
    ⟨(true,e7),((mem_neighborFinset G ..).1 hy).symm,
    fun _ hx _=>dist_eq_one_iff_adj.2 ((mem_neighborFinset G ..).1 hx)⟩⟩,
    by rw [card_neighborFinset_eq_degree,hreg,sq]⟩
 · simpa [C,cP] using card_le_of_injective (fun p : C=>P.msgA (false,p))
    fun p4 p5 he=>of_not_not fun nE=>by
     obtain ⟨l,⟨h1,h2⟩,hu⟩:=p4_o nE
     obtain ⟨p6,_,hp₃⟩:=exists_mem_notMem_of_card_lt_card (t:=univ)
      (s:=univ.filter fun p : C=>p4_a p.1 l.1 = 0)
      (by rw [p4_V l,card_univ,cP]; nlinarith)
     have hn : p4_a p6.1 l.1 ≠ 0:=by simpa using hp₃
     obtain ⟨_,_,h3,d1⟩:=hP (false,p4) (false,p6) ((p4_M ..).2 fun e=>hn (e ▸ h1))
     obtain ⟨_,_,_,d2⟩:=hP (false,p5) (false,p6) ((p4_M ..).2 fun e=>hn (e ▸ h2))
     dsimp only at he; rw [he] at d1 h3
     exact hn (hu _ ⟨by rw [p4_l]; exact ((p4_e ..).1 (dist_eq_one_iff_adj.1 d1)).2,
      by rw [p4_l]; exact ((p4_e ..).1 (dist_eq_one_iff_adj.1 d2)).2⟩ ▸ ((p4_e ..).1 h3).2)
 · let N:=G.neighborFinset (false,e7)
   have hp (z : N) : ∃ y,G.Adj z.1 y ∧ y ≠ (false,e7) :=
    let ⟨y,hy,hn⟩:=exists_mem_ne (s:=G.neighborFinset z.1)
     (by rw [card_neighborFinset_eq_degree,hreg]; omega) (false,e7)
    ⟨y,(mem_neighborFinset G ..).1 hy,hn⟩
   let f (z : N):=P.msgB (hp z).choose (P.msgA (false,e7))
   have rC (z : N) : P.outA (false,e7) (f z) = z.1:=by
    obtain ⟨zY,yN⟩:=(hp z).choose_spec; set y:=(hp z).choose
    have xZ:=(mem_neighborFinset G ..).1 z.2
    have z1:=Bool.eq_true_of_not_eq_false ((p4_e ..).1 xZ).1.symm
    have y1:=Bool.eq_false_iff.2 (z1 ▸ ((p4_e ..).1 zY).1).symm
    have pY : e7 ≠ y.2:=fun e=>yN (Prod.ext y1 e.symm)
    obtain ⟨a1,a2,_⟩:=hP (false,e7) y
     (by rw [show y = (false,y.2) from Prod.ext y1 rfl]; exact (p4_M ..).2 pY)
    obtain ⟨_,_,hu⟩:=p4_o pY
    exact Prod.ext ((Bool.eq_true_of_not_eq_false ((p4_e ..).1 a1).1.symm).trans z1.symm)
     ((hu _ ⟨((p4_e ..).1 a1).2,
      by rw [p4_l]; exact ((p4_e ..).1 (dist_eq_one_iff_adj.1 a2)).2⟩).trans
      (hu z.1.2 ⟨((p4_e ..).1 xZ).2,by rw [p4_l]; exact ((p4_e ..).1 zY).2⟩).symm)
   have:=card_le_of_injective f fun a b e=>Subtype.ext (by rw [← rC a,← rC b,e])
   rwa [Fintype.card_coe,card_neighborFinset_eq_degree,hreg,Fintype.card_fin] at this
 · have mR {b A B} (hA : ∀ x ∈ A,x.1 = b) (ht : IsTerminalRect G 2 A B) :
    A.card*(B.filter (·.1 = b)).card ≤ (q+1)^2 :=
    p4_2 b A _ hA (fun _ h=>(mem_filter.1 h).2)
     ⟨fun x hx=>let ⟨w,a,c⟩:=ht.1 x hx; ⟨w,a,fun y hy=>c y (mem_filter.1 hy).1⟩,
      fun y hy=>ht.2 y (mem_filter.1 hy).1⟩
   have nT : ¬IsTerminalRect G 2 univ univ:=fun ht=>by
    have:=mR (b:=false) (A:=sd false) (B:=univ) (fun _ h=>(mem_filter.1 h).2)
     ⟨fun x _=>ht.1 x (mem_univ _),fun y _ =>
      let ⟨w,a,c⟩:=ht.2 y (mem_univ _); ⟨w,a,fun x _=>c x (mem_univ _)⟩⟩
    change (sd false).card*(sd false).card ≤ _ at this; rw [sD] at this; nlinarith
   have hm : ∀ d m,1 ≤ m → ∀ b A B,(∀ x ∈ A,x.1 = b) → GraphDistChop G 2 d m A B →
    A.card*(B.filter (·.1 = b)).card ≤ m^d*(q+1)^2:=fun d m hm=>by
    induction d with
    | zero=>intro b A B hA h; simpa using mR hA h
    | succ d ih =>
     intro b A B hA h; rcases h with ht | ⟨A',hA',hc,hl⟩
     · exact (mR hA ht).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hm))
     · have hi:=ih b _ A' (fun _ h=>(mem_filter.1 h).2) (hl _ (filter_subset ..))
       rw [filter_true_of_mem fun x hx=>hA x (hA' hx),mul_comm] at hi
       rw [pow_succ',mul_assoc]
       exact (Nat.mul_le_mul_right _ hc).trans ((mul_assoc ..).trans_le (Nat.mul_le_mul_left m hi))
   rintro (_ | d) m h; · exact (nT h).elim
   obtain ⟨A',_,hc,hl⟩:=h.resolve_left nT
   rw [card_univ,cV,← card_filter_add_card_filter_not (s:=A') (p:=(·.1 = false)),
    mul_add] at hc; simp only [Bool.not_eq_false] at hc
   have m1:=Nat.pos_of_ne_zero fun h0 : m = 0=>by simp only [h0,zero_mul] at hc; nlinarith
   obtain ⟨b,hb⟩ : ∃ b,q^2+q+1 ≤ m*(A'.filter (·.1 = b)).card :=
    if hf : q^2+q+1 ≤ m*(A'.filter (·.1 = false)).card then ⟨false,hf⟩
    else ⟨true,by linarith⟩
   have lE:=hm d m m1 b (sd b) A' (fun _ h=>(mem_filter.1 h).2) (hl _ (subset_univ _))
   rw [sD b] at lE
   exact (Nat.mul_lt_mul_right (by nlinarith : 0 < (q+1)^2)).1
    (lt_of_lt_of_le (by nlinarith) (((sq _).trans_le (Nat.mul_le_mul_left _ hb)).trans
     (by rw [mul_left_comm,pow_succ' m,mul_assoc m]; exact Nat.mul_le_mul_left m lE)))
 · let P7:=sd false; let rs:=p4_g T P7 P7
   have tQ:=p4_I (fun u=>⟨_,(p4_f hreg u ⟨0,by omega⟩).2⟩) T P7 P7
    fun x _ y _ d=>hT x y d
   have aR : (q^2+q+1)^2 = (rs.map fun R=>R.1.card*R.2.card).sum:=by
    rw [sq,← sD false]; simpa [rs,card_product] using (p4_y (fun _=>True) T P7 P7).symm
   let rec bD : ∀ l : List ℕ,(∀ a ∈ l,a ≤ (q+1)^2) → l.sum ≤ l.length*(q+1)^2
    | [],_=>by simp
    | a :: t,h=>by
     simp only [List.sum_cons,List.length_cons,add_mul,one_mul,add_comm (t.length*_)]
     exact add_le_add (h _ List.mem_cons_self) (bD t fun _ m=>h _ (mem_cons_of_mem _ m))
   have sN:=(bD _ fun a ha=>by
    obtain ⟨R,hR,rfl⟩:=List.mem_map.1 ha; obtain ⟨h1,h2⟩:=p4_P T P7 P7 R hR
    exact p4_2 false R.1 R.2 (fun _ h=>(mem_filter.1 (h1 h)).2)
     (fun _ h=>(mem_filter.1 (h2 h)).2) (tQ R hR)).trans
    (by simpa using Nat.mul_le_mul_right ((q+1)^2) (p4_H T P7 P7))
   have lG:=Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (sq_pos_of_pos (Nat.cast_pos.2 (by omega))) (show (q : ℝ)^2 < 2^T.depth by
     exact_mod_cast (Nat.mul_lt_mul_right (by nlinarith : 0 < (q+1)^2)).1
      (lt_of_lt_of_le (by nlinarith) (aR ▸ sN)))
   rwa [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one,
    Nat.cast_ofNat] at lG
private lemma p4_p {n : ℕ} (u v : InfTreeVertex n) :
 (infiniteRegTree n).Adj u v ↔ (∃ a, v.1 = a :: u.1) ∨ ∃ a, u.1 = a :: v.1 :=
 ⟨And.right,fun h=>⟨fun e=>by
  subst e; rcases h with ⟨_,g⟩ | ⟨_,g⟩ <;> exact absurd (congrArg List.length g) (by simp),h⟩⟩
private lemma p4_K {n : ℕ} : ∀ u (z : List (Fin n)), (u ++ z).IsChain (· ≠ ·) → z.IsChain (· ≠ ·)
 | [],_,h=>h
 | _ :: u,z,h=>p4_K u z (p4_n h)
private lemma p4_8 (n : ℕ) : (infiniteRegTree n).egirth = ⊤ :=
 egirth_eq_top.2 fun _ w hw=>by
  classical
  let rec mx : ∀ l : List (InfTreeVertex n),l ≠ [] → ∃ x ∈ l,∀ y ∈ l,y.1.length ≤ x.1.length
   | [],h=>(h rfl).elim
   | [a],_=>⟨a,by simp,by simp⟩
   | a :: b :: t,_=>let ⟨x,hx,hm⟩:=mx (b :: t) (by simp)
    if h : x.1.length ≤ a.1.length then ⟨a,List.mem_cons_self,fun y hy =>
     (List.mem_cons.1 hy).elim (· ▸ le_rfl) fun g=>(hm y g).trans h⟩
    else ⟨x,mem_cons_of_mem _ hx,fun y hy =>
     (List.mem_cons.1 hy).elim (fun e=>e ▸ by omega) (hm y)⟩
  obtain ⟨x,xM,hm⟩:=mx w.support (by simp)
  have hc:=hw.rotate xM
  rcases hr : w.rotate x xM with _ | ⟨h₁,p⟩; · exact hc.ne_nil hr
  have pR {y} (ha : (infiniteRegTree n).Adj x y) (hs : y ∈ (w.rotate x xM).support) :
   y.1 = x.1.tail:=by
   have hl:=hm y (((mem_support_append_iff ..).1 hs).elim
    (fun g=>support_dropUntil_subset_support w xM g)
    (fun g=>support_takeUntil_subset_support w xM g))
   rcases (p4_p x y).1 ha with ⟨_,e⟩ | ⟨_,e⟩; exacts [by simp [e] at hl,by simp [e]]
  obtain ⟨z,h₂,he,hs⟩:=p4_1 p (Nat.pos_of_ne_zero fun h0 =>
   (infiniteRegTree n).ne_of_adj h₁ (eq_of_length_eq_zero h0).symm)
  have ze : _ = z:=Subtype.ext ((pR h₁ (by simp [hr])).trans
   (pR h₂.symm (by rw [hr]; exact mem_cons_of_mem _ hs)).symm)
  rw [hr] at hc; exact ((cons_isCycle_iff p h₁).1 hc).2
   ((by rintro _ _ rfl h; rwa [Sym2.eq_swap] : ∀ a b,a = b → s(b,x) ∈ p.edges →
    s(x,a) ∈ p.edges) _ _ ze he)
private lemma p4_ak {n : ℕ} (l4 l5 : List (Fin n)) :
 ∃ u v z, l4 = u ++ z ∧ l5 = v ++ z ∧ (u = [] ∨ v = [] ∨ u.getLast? ≠ v.getLast?) := by
 let rec f : ∀ s t : List (Fin n),∃ z u v,s = z ++ u ∧ t = z ++ v ∧
  (u = [] ∨ v = [] ∨ u.head? ≠ v.head?)
  | [],t=>⟨[],[],t,rfl,rfl,Or.inl rfl⟩
  | a :: s,[]=>⟨[],a :: s,[],rfl,rfl,Or.inr (Or.inl rfl)⟩
  | a :: s,b :: t=>if h : a = b then let ⟨z,u,v,a1,a2,a3⟩:=f s t
   ⟨a :: z,u,v,by simp [a1],by simp [h,a2],a3⟩
   else ⟨[],a :: s,b :: t,rfl,rfl,by simp [h]⟩
 obtain ⟨z,u,v,h1,h2,h3⟩:=f l4.reverse l5.reverse
 exact ⟨u.reverse,v.reverse,z.reverse,
  by simpa [List.reverse_append] using congrArg List.reverse h1,
  by simpa [List.reverse_append] using congrArg List.reverse h2,
  by rcases h3 with rfl | rfl | h <;> simp_all [List.getLast?_reverse]⟩
private def p4_h {n : ℕ} : ∀ (u z : List (Fin n)) (h : (u ++ z).IsChain (· ≠ ·)),
 (infiniteRegTree n).Walk ⟨u ++ z, h⟩ ⟨z, p4_K u z h⟩
 | [],_,_ => .nil
 | a :: u,z,h => .cons ((p4_p ..).2 (Or.inr ⟨a,rfl⟩)) (p4_h u z (p4_n h))
private lemma p4_5 {n : ℕ} : ∀ (u z : List (Fin n)) (h : (u ++ z).IsChain (· ≠ ·)),
 p4_c (p4_h u z h) ∧ (p4_h u z h).length = u.length ∧
 ∀ a, u.getLast? = some a → ((p4_h u z h).reverse.getVert 1).1 = a :: z
 | [],_,_=>⟨trivial,rfl,by simp⟩
 | [_],_,_=>⟨trivial,rfl,fun _ h=>by cases h; rfl⟩
 | a :: b :: u,z,h=>by
  obtain ⟨nb,hl,hg⟩:=p4_5 (b :: u) z (p4_n h)
  refine ⟨⟨fun e=>by
   have:=congrArg (fun x : InfTreeVertex n=>x.1.length) e
   simp only [List.cons_append,List.length_cons] at this; omega,nb⟩,
   (length_cons ..).trans (congrArg (· + 1) hl),fun c hc => ?_⟩
  rw [getLast?_cons_cons] at hc; cases u with
  | nil=>cases hc; rfl
  | cons _ _ =>
   let qr := (p4_h (b :: _) z (p4_n h)).reverse
   have ql : 1 < qr.length := by rw [(p4_h (b :: _) z (p4_n h)).length_reverse,hl]; simp
   have hr := Walk.reverse_cons ((p4_p ⟨_,h⟩ _).2 (Or.inr ⟨a,rfl⟩)) (p4_h (b :: _) z (p4_n h))
   exact (congrArg Subtype.val ((congrArg (Walk.getVert · 1) hr).trans
    ((Walk.getVert_append qr _ 1).trans (if_pos ql)))).trans (hg c hc)
private lemma p4_9 {n : ℕ} (u v z : List (Fin n)) (hu : (u ++ z).IsChain (· ≠ ·))
 (hv : (v ++ z).IsChain (· ≠ ·)) (hd : u = [] ∨ v = [] ∨ u.getLast? ≠ v.getLast?) :
 (infiniteRegTree n).edist ⟨u ++ z, hu⟩ ⟨v ++ z, hv⟩ = ((u.length + v.length : ℕ) : ℕ∞) := by
 obtain ⟨nu,lu,gu⟩:=p4_5 u z hu; obtain ⟨nv,lv,gv⟩:=p4_5 v z hv
 have nB : p4_c ((p4_h u z hu).append (p4_h v z hv).reverse):=by
  rcases hd with rfl | rfl | nE
  · exact p4_G _ nv
  · exact (Walk.append_nil _).symm ▸ nu
  · let rec jn : ∀ {x y} (p : (infiniteRegTree n).Walk ⟨z,p4_K u z hu⟩ x)
     (q : (infiniteRegTree n).Walk ⟨z,p4_K u z hu⟩ y),p4_c p → p4_c q →
     (p.length ≠ 0 → q.length ≠ 0 → p.getVert 1 ≠ q.getVert 1) → p4_c (p.reverse.append q)
     | _,_,.nil,_,_,hq,_=>hq
     | _,_,.cons _ _,.nil,hp,_,_=>Walk.append_nil _ ▸ p4_G _ hp
     | _,_,.cons a p,.cons b q,hp,hq,h=>by
      have he := (congrArg (·.append (.cons b q)) (Walk.reverse_cons a p)).trans
       (Walk.append_assoc p.reverse (.cons a.symm .nil) (.cons b q)).symm
      exact he.symm▸p4_U a p b q hp hq fun ev=>h (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
       ((p.getVert_cons_succ a).trans (p.getVert_zero.trans
        (ev.trans (q.getVert_zero.symm.trans (q.getVert_cons_succ b).symm))))
    exact Walk.reverse_reverse (p4_h u z hu) ▸ jn (p4_h u z hu).reverse (p4_h v z hv).reverse
     (p4_G _ nu) (p4_G _ nv) fun h1 h2 e=>nE (by
      rcases u9 : u.getLast? with _ | a
      · cases h1 ((length_reverse _).trans
         (lu.trans (congrArg List.length (List.getLast?_eq_none_iff.1 u9))))
      rcases v9 : v.getLast? with _ | b
      · cases h2 ((length_reverse _).trans
         (lv.trans (congrArg List.length (List.getLast?_eq_none_iff.1 v9))))
      exact congrArg some (List.cons.inj ((gu a u9).symm.trans
       ((congrArg Subtype.val e).trans (gv b v9)))).1)
 have hl : ((p4_h u z hu).append (p4_h v z hv).reverse).length = u.length+v.length:=
  ((p4_h u z hu).length_append _).trans (by rw [(p4_h v z hv).length_reverse,lu,lv])
 exact hl ▸ p4_7 (by rw [p4_8]; exact WithTop.coe_lt_top _) _ nB hl.le
private lemma p4_0 {n : ℕ} (u v z : List (Fin n)) (hu : (u ++ z).IsChain (· ≠ ·))
 (hv : (v ++ z).IsChain (· ≠ ·)) (hd : u = [] ∨ v = [] ∨ u.getLast? ≠ v.getLast?) :
 (infiniteRegTree n).dist ⟨u ++ z, hu⟩ ⟨v ++ z, hv⟩ = u.length + v.length := by
 change ((infiniteRegTree n).edist _ _).toNat = _; rw [p4_9 u v z hu hv hd,ENat.toNat_natCast]
private def p4_J (n : ℕ) (hn : 2 ≤ n) : ℕ → InfTreeVertex n
 | 0=>infTreeRoot n
 | m+1=>match p4_J n hn m with
  | ⟨[],_⟩=>⟨[⟨0,by omega⟩],isChain_singleton _⟩
  | ⟨a :: r,h⟩=>⟨(if a.1 = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩) :: a :: r,
   isChain_cons_cons.2 ⟨by split_ifs <;> simp [Fin.ext_iff] <;> omega,h⟩⟩
private lemma p4_infinite_tree_part1 (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    Infinite (InfTreeVertex n) ∧
    (infiniteRegTree n).Connected ∧
    (infiniteRegTree n).egirth = ⊤ ∧
    (∀ v : InfTreeVertex n,
      ∃ s : Finset (InfTreeVertex n),
        (s : Set (InfTreeVertex n)) = (infiniteRegTree n).neighborSet v ∧ s.card = n) ∧
    ∃ T : BinaryGraphProtocol (InfTreeVertex n),
      T.rounds ≤ 3 ∧
      T.depth ≤ Nat.clog 2 n + Nat.clog 2 (2 * k + 1) + 1 ∧
      T.depth ≤ Nat.clog 2 n + Nat.clog 2 (2 * k + 1) + Nat.clog 2 (k + 1) ∧
      SolvesBinaryGraphDist (infiniteRegTree n) k T := by
 classical
 let V:=InfTreeVertex n; let G:=infiniteRegTree n
 let rec aL : ∀ m,(p4_J n hn m).1.length = m
  | 0=>rfl
  | m+1=>by
   have ih:=aL m; simp only [p4_J]; rcases g : p4_J n hn m with ⟨_ | _,_⟩ <;> simp_all
 let M:=2*k+1
 let rc (m l : ℕ):=(m+k+M - l % M) % M / 2
 have rC a b s (h : a+b = k) : rc ((a+s) % M) (b+s) = a:=by
  have:=div_add_mod (a+s) M; have:=div_add_mod (b+s) M
  have:=mod_lt (b+s) (show 0 < M by omega)
  have hc:=congrArg (· % M) (show (a+s) % M+k+M - (b+s) % M+M*((a+s) / M) =
   2*a+M*((b+s) / M+1) by rw [Nat.mul_succ]; omega)
  simp only [Nat.add_mul_mod_self_left,mod_eq_of_lt (show 2*a < M by omega)] at hc
  simp only [rc,hc]; omega
 let pQ : V → V | ⟨[],h⟩=>⟨[],h⟩ | ⟨_ :: r,h⟩=>⟨r,p4_n h⟩
 let pH (p : ℕ) (x : V) : V :=
  if hp : p < n then if hc : ((⟨p,hp⟩ : Fin n) :: x.1).IsChain (· ≠ ·) then ⟨_,hc⟩ else x else x
 let pI (w : List (Fin n)):=(w[k - 1]?.map Fin.val).getD 0
 let bL m : BinaryGraphProtocol V:=p4_i true (pI ·.1) (clog 2 n) 0
  fun p => .leaf pQ fun y=>if rc m y.1.length = k then pH p y else pQ y
 let bR : BinaryGraphProtocol V :=
  p4_i false (pI ·.1) (clog 2 n) 0 fun p => .leaf (pH p) pQ
 let T : BinaryGraphProtocol V:=p4_i true (·.1.length % M) (clog 2 M) 0
  fun m => .bob (fun y=>if rc m y.1.length = 0 then true else false) (bL m) bR
 have tD : T.depth ≤ clog 2 n+clog 2 M+1 :=
  (p4_x true _ _ 0 (1+clog 2 n) _ fun m=>by
   have:=p4_x true (fun x : V=>pI x.1) (clog 2 n) 0 0
    (fun p => .leaf pQ fun y=>if rc m y.1.length = k then pH p y else pQ y) fun _=>le_rfl
   have:=p4_x false (fun y : V=>pI y.1) (clog 2 n) 0 0
    (fun p => .leaf (pH p) pQ) fun _=>le_rfl
   simp only [depth,bL,bR] at *; omega).trans (by omega)
 have hcn : G.Connected :=
  { preconnected:=fun x y=>⟨((p4_h x.1 [] (by simpa using x.2)).append
     (p4_h y.1 [] (by simpa using y.2)).reverse).copy
     (Subtype.ext (by simp)) (Subtype.ext (by simp))⟩
    nonempty:=⟨infTreeRoot n⟩ }
 refine ⟨Infinite.of_injective (p4_J n hn) fun i j h=>by rw [← aL i,← aL j,h],
  hcn,p4_8 n,?_,T,
  (p4_ag T).trans (Nat.add_le_add_left (p4_w true _ _ 0 2 _ fun m=>by
   have l : (bL m).alternations false ≤ 1:=(p4_6 true (bL m)).trans
    (Nat.add_le_add_left (p4_w true _ _ 0 0 _ fun _=>le_rfl) 1)
   have r : bR.alternations false ≤ 0:=p4_w false _ _ 0 0 _ fun _=>le_rfl
   simp only [alternations]; omega) 1),
  tD,tD.trans (Nat.add_le_add_left (Nat.pos_of_ne_zero fun h0=>by
   have:=le_pow_clog (by omega : 1 < 2) (k+1); simp only [h0,pow_zero] at this; omega) _),
  fun x y xY => ?_⟩
 · intro v
   let nb (c : Fin n) : V:=match v with
    | ⟨[],_⟩=>⟨[c],isChain_singleton c⟩
    | ⟨a :: r,hv⟩=>if h : c ≠ a then ⟨c :: a :: r,isChain_cons_cons.2 ⟨h,hv⟩⟩
     else ⟨r,p4_n hv⟩
   refine ⟨univ.image nb,by
    ext w; simp only [coe_image,coe_univ,Set.image_univ,Set.mem_range,mem_neighborSet,p4_p]
    rcases v with ⟨_ | ⟨a,r⟩,hv⟩
    · exact ⟨fun ⟨c,e⟩=>Or.inl ⟨c,by rw [← e]⟩,fun h=>h.elim
       (fun ⟨c,e⟩=>⟨c,Subtype.ext e.symm⟩) fun ⟨_,e⟩=>by simp at e⟩
    · refine ⟨fun ⟨c,e⟩ => ?_,fun h=>h.elim (fun ⟨c,e⟩ =>
       ⟨c,Subtype.ext (by simp [nb,(isChain_cons_cons.1 (e ▸ w.2)).1,e])⟩)
       fun ⟨_,e⟩=>⟨a,Subtype.ext (by simp [nb,(List.cons.inj e).2])⟩⟩
      by_cases hca : c ≠ a
      · exact Or.inl ⟨c,congrArg Subtype.val (e.symm.trans (dif_pos hca))⟩
      · exact Or.inr ⟨a,congrArg (a :: ·) (congrArg Subtype.val ((dif_neg hca).symm.trans e))⟩,
    (card_image_of_injective _ fun c4 c5 e=>by
     rcases v with ⟨_ | ⟨a,r⟩,hv⟩
     · exact (List.cons.inj (congrArg Subtype.val e)).1
     · by_cases h1 : c4 ≠ a <;> by_cases h2 : c5 ≠ a
       · exact (List.cons.inj (congrArg Subtype.val ((dif_pos h1).symm.trans
          (e.trans (dif_pos h2))))).1
       · have:=congrArg (fun x:V=>x.1.length) ((dif_pos h1).symm.trans (e.trans (dif_neg h2)))
         simp only [List.length_cons] at this; omega
       · have:=congrArg (fun x:V=>x.1.length) ((dif_neg h1).symm.trans (e.trans (dif_pos h2)))
         simp only [List.length_cons] at this; omega
       · exact (not_not.1 h1).trans (not_not.1 h2).symm).trans (by simp)⟩
 · obtain ⟨u,v,z,hx,hy,hd⟩:=p4_ak x.1 y.1
   have k9 : u.length+v.length = k:=by
    have h:=p4_0 u v z (hx ▸ x.2) (hy ▸ y.2) hd
    rwa [show (⟨u ++ z,_⟩ : V) = x from Subtype.ext hx.symm,
     show (⟨v ++ z,_⟩ : V) = y from Subtype.ext hy.symm,xY,eq_comm] at h
   have hr : rc (x.1.length % M) y.1.length = u.length:=by
    simpa only [hx,hy,List.length_append] using rC u.length v.length z.length k9
   have pL (w : List (Fin n)) : pI w < 2^clog 2 n:=lt_of_lt_of_le
    (by simp only [pI]; cases w[k - 1]? with | none=>dsimp; omega | some c=>exact c.2)
    (le_pow_clog (by omega) n)
   have pO (a b : V) (s t w : List (Fin n)) (ha : a.1 = s ++ w) (hb : b.1 = t ++ w)
    (hs : s ≠ []) (sT : s = [] ∨ t = [] ∨ s.getLast? ≠ t.getLast?)
    (hl : s.length+t.length = k) : G.Adj a (pQ a) ∧ G.dist (pQ a) b = k - 1:=by
    rcases a with ⟨_ | ⟨c7,r7⟩,a0⟩ <;> rcases s with _ | ⟨_,s'⟩
    · exact (hs rfl).elim
    · simp at ha
    · exact (hs rfl).elim
    · rcases List.cons.inj ha with ⟨rfl,rfl⟩
      have h:=p4_0 s' t w (p4_n a0) (hb ▸ b.2)
       (by cases s' <;> simp_all [getLast?_cons_cons])
      rw [show (⟨t ++ w,_⟩ : V) = b from Subtype.ext hb.symm] at h
      exact ⟨(p4_p ..).2 (Or.inr ⟨c7,rfl⟩),h.trans (by simp only [List.length_cons] at hl; omega)⟩
   have pS (a b : V) (t : List (Fin n)) (hb : b.1 = t ++ a.1) (ht : t.length = k) :
    G.Adj a (pH (pI b.1) a) ∧ G.dist (pH (pI b.1) a) b = k - 1:=by
    rcases t.eq_nil_or_concat with rfl | ⟨t',c,ht'⟩
    · simp only [List.length_nil] at ht; omega
    rw [List.concat_eq_append] at ht'; subst ht'
    have tL : t'.length = k - 1:=by
     simp only [List.length_append,List.length_singleton] at ht; omega
    have b9 : b.1 = t' ++ c :: a.1:=by simpa using hb
    have cH:=p4_K t' (c :: a.1) (b9 ▸ b.2)
    have hi : pI b.1 = c.1 := by simp [pI,b9,← tL]
    rw [hi,show pH c.1 a = ⟨c :: a.1,cH⟩ from (dif_pos c.2).trans (dif_pos cH)]
    have h:=p4_0 [] t' (c :: a.1) cH (b9 ▸ b.2) (Or.inl rfl)
    rw [show (⟨t' ++ c :: a.1,_⟩ : V) = b from Subtype.ext b9.symm] at h
    exact ⟨(p4_p ..).2 (Or.inl ⟨c,rfl⟩),by simpa [tL] using h⟩
   dsimp only [T]; rw [p4_O true _ _ _ x y ((mod_lt _ (by dsimp [M]; omega)).trans_le
    (le_pow_clog (by omega) M))]; simp only [↓reduceIte,BinaryGraphProtocol.eval,hr]
   by_cases u0 : u.length = 0
   · obtain rfl:=List.eq_nil_of_length_eq_zero u0; simp only [List.nil_append] at hx
     simp only [List.length_nil,↓reduceIte,bR]
     rw [p4_O false _ _ _ x y (by simpa using pL y.1)]
     have vL : v.length = k:=by simpa using k9
     obtain ⟨a1,a2⟩:=pS x y v (by rw [hy,hx]) vL
     exact ⟨a1,a2,pO y x v [] z hy (by simpa using hx)
      (by rintro rfl; simp only [List.length_nil] at vL; omega)
      (Or.inr (Or.inl rfl)) (by simpa using vL)⟩
   · simp only [u0,↓reduceIte,bL]; rw [p4_O true _ _ _ x y (by simpa using pL x.1)]
     simp only [↓reduceIte,BinaryGraphProtocol.eval,hr]
     obtain ⟨a1,a2⟩:=pO x y u v z hx hy (by rintro rfl; exact u0 rfl) hd k9
     by_cases uK : u.length = k <;> simp only [uK,↓reduceIte]
     · obtain rfl : v = []:=List.eq_nil_of_length_eq_zero (by omega)
       exact ⟨a1,a2,pS y x u (by simpa [hy] using hx) uK⟩
     · exact ⟨a1,a2,pO y x v u z hy hx (by rintro rfl; simp_all) (by tauto)
        (add_comm u.length v.length ▸ k9)⟩
open scoped Classical in
private lemma p4_high_girth_ball_iso {V : Type*} [Fintype V] (G : SimpleGraph V) (n k : ℕ)
    (_hn : 2 ≤ n) (hreg : G.IsRegularOfDegree n) (hgirth : (2 * k + 1 : ℕ∞) < G.egirth) (v : V) :
    Nonempty (G.induce (closedBallSet G v k) ≃g
      (infiniteRegTree n).induce (closedBallSet (infiniteRegTree n) (infTreeRoot n) k)) := by
 have hm (w : InfTreeVertex n) :
  w ∈ closedBallSet (infiniteRegTree n) (infTreeRoot n) k ↔ w.1.length ≤ k:=by
  have h:=p4_9 [] w.1 [] .nil (by simpa using w.2) (Or.inl rfl)
  rw [show (⟨w.1 ++ [],_⟩ : InfTreeVertex n) = w from Subtype.ext (by simp)] at h
  change (infiniteRegTree n).edist ⟨[] ++ [],.nil⟩ w ≤ _ ↔ _; rw [h]; simp
 let f : closedBallSet (infiniteRegTree n) (infTreeRoot n) k → closedBallSet G v k :=
  fun ⟨w,hw⟩=>let r:=p4_b hreg v w.1 w.2; ⟨r.1.1,by
   change G.edist v _ ≤ _; rw [SimpleGraph.edist_comm]
   exact (edist_le r.1.2).trans (by rw [r.2.2]; exact Nat.cast_le.2 ((hm w).1 hw))⟩
 let eq:=(Equiv.ofBijective f ⟨fun ⟨w4,h₁⟩ ⟨w5,h₂⟩ e=>Subtype.ext (Subtype.ext
  (p4_Q hreg v w4.1 w4.2 w5.1 w5.2 (by
   have:=(hm w4).1 h₁; have:=(hm w5).1 h₂
   rcases r4 : p4_b hreg v w4.1 w4.2 with ⟨⟨u4,p4⟩,n4,l4⟩
   rcases r5 : p4_b hreg v w5.1 w5.2 with ⟨⟨u5,p5⟩,n5,l5⟩
   obtain rfl : u4 = u5:=by simpa [f,r4,r5] using congrArg Subtype.val e
   dsimp only at l4 l5 ⊢; congr 1
   exact p4_u p4 p5 n4 n5 (lt_trans (by exact_mod_cast
    (by omega : p4.length+p5.length < 2*k+1)) hgirth)))),fun ⟨u,hu⟩=>by
  have u9 : G.edist u v ≤ k:=SimpleGraph.edist_comm (G:=G) .. ▸ hu
  obtain ⟨p,hp⟩:=exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top k) u9)
  obtain ⟨w,hw,he⟩:=p4_R hreg v p.bypass (p4_L _ p.bypass_isPath)
  have hl:=(p4_b hreg v w hw).2.2; rw [he] at hl
  exact ⟨⟨⟨w,hw⟩,(hm _).2 (hl ▸ p.length_bypass_le_length.trans (Nat.cast_le.1 (hp ▸ u9)))⟩,
   Subtype.ext (by simp [f,he])⟩⟩).symm
 refine ⟨{ toEquiv:=eq,map_rel_iff' := fun {x y} => ?_ }⟩
 obtain ⟨⟨w4,h₁⟩,rfl⟩:=eq.symm.surjective x; obtain ⟨⟨w5,h₂⟩,rfl⟩:=eq.symm.surjective y
 simp only [Equiv.apply_symm_apply,induce_adj]
 change _ ↔ G.Adj (p4_b hreg v w4.1 w4.2).1.1 (p4_b hreg v w5.1 w5.2).1.1
 have:=(hm w4).1 h₁; have:=(hm w5).1 h₂
 refine ⟨fun h => ?_,fun h => ?_⟩
 · rcases (p4_p w4 w5).1 h with ⟨c,hc⟩ | ⟨c,hc⟩
   · rcases w5 with ⟨_,hw⟩; dsimp at hc; subst hc; exact (p4_D hreg v c w4.1 hw).choose.symm
   · rcases w4 with ⟨_,hw⟩; dsimp at hc; subst hc; exact (p4_D hreg v c w5.1 hw).choose
 · have pR (u4 u5 : InfTreeVertex n)
    (e : G.Adj (p4_b hreg v u4.1 u4.2).1.1 (p4_b hreg v u5.1 u5.2).1.1)
    (he : (p4_b hreg v u4.1 u4.2).1.2 = .cons e (p4_b hreg v u5.1 u5.2).1.2) :
    ∃ c,u4.1 = c :: u5.1:=by
    rcases u4 with ⟨_ | ⟨c,t⟩,hu⟩
    · have:=(p4_b hreg v [] hu).2.2; rw [he] at this; simp at this
    · obtain ⟨ec,hc⟩:=p4_D hreg v c t hu
      exact ⟨c,congrArg (c :: ·) (p4_Q hreg v t _ u5.1 u5.2
       (p4_ah (h₁ := e) (h₂ := ec) (by rw [← he,← hc])).symm)⟩
   set r4:=p4_b hreg v w4.1 w4.2; set r5:=p4_b hreg v w5.1 w5.2
   by_cases hb : r4.1.2.length ≠ 0 ∧ r4.1.2.getVert 1 = r5.1.1
   · obtain ⟨e4,q,hq⟩ :
      ∃ (e4 : G.Adj r4.1.1 r5.1.1) (q : G.Walk r5.1.1 v),r4.1.2 = .cons e4 q:=by
      clear_value r4; rcases r4 with ⟨⟨_,_ | ⟨e4,q⟩⟩,_⟩; · exact (hb.1 rfl).elim
      cases (by simpa using hb.2 : _ = r5.1.1); exact ⟨e4,q,rfl⟩
     have l4:=r4.2.2; have l5:=r5.2.2; rw [hq,length_cons] at l4
     exact (p4_p w4 w5).2 (Or.inr (pR w4 w5 e4 (p4_u q r5.1.2
      ((p4_q e4 q).1 (hq ▸ r4.2.1)).1 r5.2.1 (lt_trans (by exact_mod_cast
       (by omega : q.length+r5.1.2.length < 2*k+1)) hgirth) ▸ hq)))
   · have:=r4.2.2; have:=r5.2.2
     exact (p4_p w4 w5).2 (Or.inl (pR w5 w4 h.symm (p4_u r5.1.2 _ r5.2.1
      ((p4_q _ _).2 ⟨r4.2.1,by tauto⟩) (lt_of_le_of_lt (by
       simp only [length_cons]
       exact_mod_cast (by omega : r5.1.2.length+(r4.1.2.length+1) ≤ 2*k+1)) hgirth))))
private def p4_r : ℕ → Finset (List Bool)
 | 0=>{[]}
 | L+1=>insert [] ((p4_r L).biUnion fun s=>{false :: s,true :: s})
private lemma p4_3 :
 ∀ L, (p4_r L).card ≤ 2 ^ (L + 1) - 1 ∧ ∀ s : List Bool, s.length ≤ L → s ∈ p4_r L
 | 0=>⟨by simp [p4_r],fun s h=>by cases s <;> simp_all [p4_r]⟩
 | L+1=>let ⟨hc,hm⟩:=p4_3 L
  ⟨by
   have : (p4_r (L+1)).card ≤ (p4_r L).card*2+1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right (card_biUnion_le.trans
     ((sum_le_sum fun _ _=>card_insert_le ..).trans (by simp))) 1)
   have:=Nat.one_le_pow (L+1) 2 (by omega); rw [pow_succ']; omega,
   by rintro (_ | ⟨b,t⟩) hs; exacts [mem_insert_self ..,
    mem_insert_of_mem (mem_biUnion.2 ⟨t,hm t (by simpa using hs),by cases b <;> simp⟩)]⟩
private lemma p4_F {m a : ℕ} (h : a < m) : (a + 1) % m = if a + 1 < m then a + 1 else 0 := by
 split_ifs with g; exacts [mod_eq_of_lt g,by rw [show a+1 = m by omega,Nat.mod_self]]
private lemma p4_E {m a b : ℕ} (ha : a < m) (hb : b < m) :
 (b + m - a) % m = if a ≤ b then b - a else b + m - a := by
 split_ifs <;> [rw [show b+m - a = b - a+m by omega,Nat.add_mod_right]; skip] <;>
  exact mod_eq_of_lt (by omega)
end

open scoped Classical in
/-- Structural regularity and three-round `Nat.clog 2 n + Nat.clog 2 (2 * k + 1) + 1` adaptive
binary protocol on the infinite `n`-regular tree `infiniteRegTree n` (refining Kardes and Rossman,
Theorem 6.7), together with the finite-versus-infinite complexity jump on finite `n`-regular graphs
whose closed radius-`k` balls are all isomorphic to the root radius-`k` ball of `infiniteRegTree
n`. -/
theorem infinite_tree_jump_and_local_indistinguishability (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (Infinite (InfTreeVertex n) ∧
      (infiniteRegTree n).Connected ∧
      (infiniteRegTree n).egirth = ⊤ ∧
      (∀ v : InfTreeVertex n,
        ∃ s : Finset (InfTreeVertex n),
          (s : Set (InfTreeVertex n)) = (infiniteRegTree n).neighborSet v ∧ s.card = n) ∧
      ∃ T : BinaryGraphProtocol (InfTreeVertex n),
        T.rounds ≤ 3 ∧
        T.depth ≤ Nat.clog 2 n + Nat.clog 2 (2 * k + 1) + 1 ∧
        T.depth ≤ Nat.clog 2 n + Nat.clog 2 (2 * k + 1) + Nat.clog 2 (k + 1) ∧
        SolvesBinaryGraphDist (infiniteRegTree n) k T) ∧
    (∃ n₀ : ℕ, ∀ n' : ℕ, n₀ ≤ n' →
      ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
        G.Connected ∧ G.IsRegularOfDegree n' ∧ (2 * k : ℕ∞) < G.egirth ∧
        (∀ v : Fin N,
          Nonempty (G.induce (closedBallSet G v k) ≃g
            (infiniteRegTree n').induce
              (closedBallSet (infiniteRegTree n') (infTreeRoot n') k))) ∧
        (∀ T : BinaryGraphProtocol (Fin N), SolvesBinaryGraphDist G k T →
          ((k : ℝ) / 3) * Real.logb 2 (n' : ℝ) ≤ (T.depth : ℝ))) := by
  refine ⟨p4_infinite_tree_part1 n k hn hk, max 257 ((500 * k ^ 2 * 64) ^ 6), fun n' hn' => ?_⟩
  have hn257 : 257 ≤ n' := le_trans (le_max_left _ _) hn'
  have hnbig : (500 * k ^ 2 * 64) ^ 6 ≤ n' := le_trans (le_max_right _ _) hn'
  obtain ⟨N, G, _, hconn, hreg, hg1, hspec⟩ :=
    exists_high_girth_expander_all_degrees (k + 1) n' (by omega) hn257
  have hne : Nonempty (Fin N) := hconn.nonempty
  have hg2k1 : (2 * k + 1 : ℕ∞) < G.egirth :=
    lt_of_le_of_lt (by exact_mod_cast (show 2 * k + 1 ≤ 2 * (k + 1) by omega)) hg1
  have hg2k : (2 * k : ℕ∞) < G.egirth :=
    lt_of_le_of_lt (by exact_mod_cast (show 2 * k ≤ 2 * k + 1 by omega)) hg2k1
  obtain ⟨hΛ, hmain⟩ := p12_expander_spec_ratio G k n' hk hn257 hnbig hreg hspec
  refine ⟨N, G, hconn, hreg, hg2k,
    p4_high_girth_ball_iso G n' k (by omega) hreg hg2k1, fun T hT => ?_⟩
  have hb := (spectral_chopping_and_protocol_lower_bounds G n' k _ (by omega) hk
    hreg hg2k hΛ hspec).2.2.2.2.1 T hT
  have hk2 : (0 : ℝ) < 500 * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hle : (n' : ℝ) ^ ((k : ℝ) / 3) ≤ (2 : ℝ) ^ (T.depth : ℝ) := by
    rw [Real.rpow_natCast]
    refine le_of_mul_le_mul_left ?_ hk2
    have : 225 * (k : ℝ) ^ 2 * (2 : ℝ) ^ T.depth ≤ 500 * (k : ℝ) ^ 2 * (2 : ℝ) ^ T.depth :=
      mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg (by norm_num) _)
    linarith
  have hnpos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos hnpos _) hle
  rwa [Real.logb_rpow_eq_mul_logb_of_pos hnpos, Real.logb_rpow (by norm_num) (by norm_num)] at hl

section
open SimpleGraph SimpleGraph.Walk Finset Polynomial Function Submodule Module
open BinaryGraphProtocol (depth alternations rounds)
open Fintype (card_subtype_compl card_prod card_le_of_injective equivOfCardEq
 sum_prod_type sum_bool one_lt_card)
open List (isChain_cons_cons isChain_singleton getLast?_cons_cons mem_cons_of_mem nodup_cons
 ofFn mem_append)
open Nat (le_pow_clog clog pow_le_pow_right div_add_mod mod_lt mod_eq_of_lt mod_add_mod)

open scoped Classical in
/-- Exact sharpness of the girth threshold `egirth > 2 * k`: zero-bit solvability at girth at most
`2 * k` on blown-up even cycles `C_{2 * k}[bar K_r]` (all `k >= 2`, all even degrees `2 * r >= 2`)
and complete bipartite graphs `K_{n, n}` (exact girth `4` at `k = 2`, all degrees `n >= 2`), paired
with the universal expansion-free `2 * log_2 n` protocol lower bound strictly above girth `2 * k`.
-/
theorem girth_threshold_sharpness_and_universal_lower_bound :
    (∀ k r : ℕ, 2 ≤ k → 1 ≤ r →
      (blownUpCycleGraph k r).Connected ∧
      (blownUpCycleGraph k r).IsRegularOfDegree (2 * r) ∧
      (blownUpCycleGraph k r).egirth ≤ (2 * k : ℕ∞) ∧
      (r = 1 → (blownUpCycleGraph k r).egirth = (2 * k : ℕ∞)) ∧
      ∀ d : ℕ, ∃ P : GraphDistProtocol (Fin (2 * k) × Fin r) d 0,
        SolvesGraphDist (blownUpCycleGraph k r) k P) ∧
    (∀ n : ℕ, 2 ≤ n →
      (completeBipartiteRegGraph n).Connected ∧
      (completeBipartiteRegGraph n).IsRegularOfDegree n ∧
      (completeBipartiteRegGraph n).egirth = 4 ∧
      ∀ d : ℕ, ∃ P : GraphDistProtocol (Bool × Fin n) d 0,
        SolvesGraphDist (completeBipartiteRegGraph n) 2 P) ∧
    (∀ (V : Type*) [Fintype V] [Nonempty V] (G : SimpleGraph V) (n k : ℕ),
      2 ≤ n → 1 ≤ k → G.IsRegularOfDegree n → (2 * k : ℕ∞) < G.egirth →
        (∀ T : BinaryGraphProtocol V, SolvesBinaryGraphDist G k T →
          2 * Real.logb 2 (n : ℝ) ≤ (T.depth : ℝ)) ∧
        (∀ (d L : ℕ) (P : GraphDistProtocol V d L), SolvesGraphDist G k P →
          n ^ 2 ≤ (2 ^ (L + 1) - 1) ^ d)) := by
 refine ⟨fun k r hk hr => ?_,fun n hn => ?_,fun V _ _ G n k hn hk hreg hg => ?_⟩
 · let G:=blownUpCycleGraph k r
   have hJ (u v : Fin (2*k) × Fin r) :
    G.Adj u v ↔ v.1.1 = (u.1.1+1) % (2*k) ∨ u.1.1 = (v.1.1+1) % (2*k) :=
    ⟨And.right,fun h=>⟨fun e=>by subst e; rw [p4_F u.1.2] at h; split_ifs at h <;> omega,h⟩⟩
   let z0 : Fin r:=⟨0,by omega⟩
   let vx (i : ℕ) : Fin (2*k) × Fin r:=(⟨i % (2*k),mod_lt _ (by omega)⟩,z0)
   have cp {x y z} (q : G.Walk x y) (e : y = z) (h : p4_c q) : p4_c (q.copy rfl e):=by
    subst e; exact h
   let rec wF : ∀ m i,∃ p : G.Walk (vx i) (vx (i+m)),p4_c p ∧ p.length = m ∧
    (0 < m → p.getVert 1 = vx (i+1))
    | 0,_=>⟨.nil,trivial,rfl,by omega⟩
    | 1,i=>⟨.cons ((hJ ..).2 (Or.inl (mod_add_mod ..).symm)) .nil,
     by simp [p4_c],rfl,fun _=>rfl⟩
    | m+2,i=>by
     obtain ⟨p,nb,pl,pg⟩:=wF (m+1) (i+1)
     refine ⟨.cons ((hJ ..).2 (Or.inl (mod_add_mod ..).symm))
      (p.copy rfl (congrArg vx (by omega))),(p4_q ..).2 ⟨cp p _ nb,Or.inr ?_⟩,
      by simp [pl],fun _=>by simp⟩
     rw [getVert_copy,pg (by omega)]; intro e
     have h : ((i % (2*k)+1) % (2*k)+1) % (2*k) = i % (2*k):=by
      simpa [vx,Nat.add_mod_mod,mod_add_mod,add_assoc] using congrArg (·.1.1) e
     have hi:=mod_lt i (by omega : 0 < 2*k)
     rw [p4_F hi,p4_F (by split_ifs <;> omega)] at h; split_ifs at h <;> omega
   have hV (a : Fin (2*k)) : ((a.1+2*k - 1) % (2*k)+1) % (2*k) = a.1:=by
    rw [p4_E (by omega) a.2,p4_F (by split_ifs <;> omega)]; have:=a.2; split_ifs <;> omega
   have hreg : G.IsRegularOfDegree (2*r):=fun u=>by
    let c t : Fin (2*k):=⟨t % (2*k),mod_lt _ (by omega)⟩
    rw [← card_neighborFinset_eq_degree,show G.neighborFinset u =
     univ.image (c (u.1.1+1),·) ∪ univ.image (c (u.1.1+2*k - 1),·) by
     ext ⟨a,b⟩; simp only [mem_neighborFinset,hJ,mem_union,mem_image,mem_univ,true_and,
      Prod.mk.injEq,Fin.ext_iff,c]
     have ex t : (∃ x : Fin r,t = a.1 ∧ x.1 = b.1) ↔ a.1 = t :=
      ⟨fun ⟨_,h,_⟩=>h.symm,fun h=>⟨b,h.symm,rfl⟩⟩
     rw [ex,ex]; refine or_congr_right ⟨fun h => ?_,fun h=>by rw [h,hV u.1]⟩
     simp only [p4_F a.2,p4_E (by omega : 1 < 2*k) u.1.2] at h ⊢
     have:=a.2; have:=u.1.2; split_ifs at h ⊢ <;> omega,
     card_union_of_disjoint (disjoint_left.2 fun _ p q=>by
      obtain ⟨_,_,rfl⟩:=mem_image.1 p; obtain ⟨_,_,e⟩:=mem_image.1 q
      have h:=congrArg (fun x : Fin (2*k) × Fin r=>x.1.1) e
      simp only [c,p4_F u.1.2,p4_E (by omega : 1 < 2*k) u.1.2] at h
      have:=u.1.2; split_ifs at h <;> omega)]
    simp [card_image_of_injective _ fun _ _ h=>(Prod.mk.inj h).2,two_mul]
   have hK : G.Connected :=
    { preconnected:=fun u v =>
       let rd w : G.Reachable (vx 0) w:=let ⟨p,_⟩:=wF ((w.1.1+2*k - 1) % (2*k)) 0
        ⟨(p.copy rfl (congrArg vx (zero_add _))).append
         (.cons ((hJ ..).2 (Or.inl (by simp [vx,hV w.1]))) .nil)⟩
       (rd u).symm.trans (rd v)
      nonempty:=⟨vx 0⟩ }
   have hG : G.egirth ≤ (2*k : ℕ∞):=by
    obtain ⟨p,nb,pl,_⟩:=wF (2*k) 0
    let qc := p.copy rfl (by simp [vx] : vx (0+2*k) = vx 0)
    have qL : qc.length = 2*k := (p.length_copy ..).trans pl
    have h:=p4_t (2*k) qc (le_of_eq qL) (fun e=>by
      have:=(congrArg Walk.length e).symm.trans qL; change 0 = 2*k at this; omega) (cp p _ nb)
    exact h.trans (le_of_eq (by exact_mod_cast qL))
   refine ⟨hK,hreg,hG,fun hr1=>le_antisymm hG ?_,fun d => ?_⟩
   · rw [SimpleGraph.egirth]; refine le_iInf₂ fun u w=>le_iInf fun hw=>not_lt.1 fun lT => ?_
     let S:=w.support.tail.toFinset
     have tL {a} (ha : a ∈ w.support) : a ∈ S:=List.mem_toFinset.2 (by
      rcases g : w with _ | ⟨_,q⟩; · exact (hw.ne_nil g).elim
      rw [g] at ha; exact (List.mem_cons.1 ha).elim (· ▸ end_mem_support q) id)
     obtain ⟨y,_,yN⟩:=exists_mem_notMem_of_card_lt_card (s:=S) (t:=univ) (by
      rw [(List.toFinset_card_of_nodup hw.support_nodup).trans (by simp : _ = w.length),
       show (univ : Finset (Fin (2*k) × Fin r)).card = 2*k by simp [hr1]]
      exact_mod_cast lT)
     have cL x (hx : x ∈ S) : G.neighborFinset x ⊆ S:=by
      have xM:=List.mem_of_mem_tail (List.mem_toFinset.1 hx)
      have hc:=hw.rotate xM
      rcases hR : w.rotate x xM with _ | ⟨h₁,p⟩; · exact (hc.ne_nil hR).elim
      rw [hR] at hc
      obtain ⟨z,hz,zE,zS⟩:=p4_1 p (Nat.pos_of_ne_zero fun h0 =>
       G.ne_of_adj h₁ (eq_of_length_eq_zero h0).symm)
      have mS {a} (ha : a ∈ (w.rotate x xM).support) : a ∈ S:=tL
       (((mem_support_append_iff ..).1 ha).elim
        (fun g=>support_dropUntil_subset_support w xM g)
        (fun g=>support_takeUntil_subset_support w xM g))
      have hn : _ ≠ z:=fun e=>((cons_isCycle_iff p h₁).1 hc).2
       ((by rintro _ _ rfl h; rwa [Sym2.eq_swap] :
        ∀ a b,a = b → s(b,x) ∈ p.edges → s(x,a) ∈ p.edges) _ _ e zE)
      have eQ:=eq_of_subset_of_card_le (s:={_,z}) (fun a ha=>(mem_insert.1 ha).elim
       (· ▸ (mem_neighborFinset G ..).2 h₁)
       fun g=>mem_singleton.1 g ▸ (mem_neighborFinset G ..).2 hz.symm)
       (by rw [card_neighborFinset_eq_degree,hreg x,card_pair hn]; omega)
      rw [← eQ]; exact fun a ha=>(mem_insert.1 ha).elim (· ▸ mS (by simp [hR]))
       fun g=>mem_singleton.1 g ▸ mS (by rw [hR]; exact mem_cons_of_mem _ zS)
     let rec go : ∀ {a} (_ : G.Walk a y),a ∈ S → y ∈ S
      | _,.nil,ha=>ha
      | _,.cons h q,ha=>go q (cL _ ha ((mem_neighborFinset G ..).2 h))
     obtain ⟨p⟩:=hK.preconnected u y; exact yN (go p (tL (start_mem_support w)))
   · let nX (u : Fin (2*k) × Fin r) : Fin (2*k) × Fin r :=
      (⟨(u.1.1+1) % (2*k),mod_lt _ (by omega)⟩,z0)
     have nA u : G.Adj u (nX u):=(hJ ..).2 (Or.inl rfl)
     have dT a b c : G.dist a c ≤ G.dist a b+G.dist b c :=
      let ⟨p,hp⟩:=(hK.preconnected a b).exists_walk_length_eq_dist
      let ⟨q,hq⟩:=(hK.preconnected b c).exists_walk_length_eq_dist
      (dist_le (p.append q)).trans_eq (by rw [Walk.length_append,hp,hq])
     let rec uB : ∀ m (x y : Fin (2*k) × Fin r),1 ≤ m → y.1.1 = (x.1.1+m) % (2*k) →
      G.dist x y ≤ m
      | 0,_,_,h,_=>by omega
      | 1,x,y,_,hy=>dist_le (.cons ((hJ x y).2 (Or.inl hy)) .nil)
      | m+2,x,y,_,hy=>(dT x (nX x) y).trans (by
       rw [dist_eq_one_iff_adj.2 (nA x),add_comm]; refine Nat.add_le_add_right
        (uB (m+1) (nX x) y (by omega) ?_) 1
       dsimp only [nX]; rw [mod_add_mod,hy]; exact congrArg (· % (2*k)) (by omega))
     have df (a b : Fin (2*k)) : b.1 = (a.1+(b.1+2*k - a.1) % (2*k)) % (2*k):=by
      rw [p4_E a.2 b.2]; have:=a.2; have:=b.2; split_ifs
      · rw [Nat.add_sub_of_le ‹_›,mod_eq_of_lt b.2]
      · rw [show a.1+(b.1+2*k - a.1) = b.1+2*k by omega,Nat.add_mod_right,
         mod_eq_of_lt b.2]
     have sT (x y : Fin (2*k) × Fin r) (xY : G.dist x y = k) :
      G.Adj x (nX x) ∧ G.dist (nX x) y = k - 1:=by
      refine ⟨nA x,le_antisymm ?_ (by
       have:=dT x (nX x) y; rw [xY,dist_eq_one_iff_adj.2 (nA x)] at this; omega)⟩
      by_cases he : x.1 = y.1
      · have ha : G.Adj (nX x) y:=(hJ ..).2 (Or.inr (by rw [← he]))
        have:=dist_le (.cons (nA x) (.cons ha .nil)); rw [dist_eq_one_iff_adj.2 ha]; omega
      · set d1:=(y.1.1+2*k - x.1.1) % (2*k); set d2:=(x.1.1+2*k - y.1.1) % (2*k)
        have nE:=Fin.val_ne_of_ne he
        have hs : 1 ≤ d1 ∧ 1 ≤ d2 ∧ d1+d2 = 2*k:=by
         simp only [d1,d2,p4_E x.1.2 y.1.2,p4_E y.1.2 x.1.2]
         have:=x.1.2; have:=y.1.2; split_ifs <;> omega
        have:=uB d1 x y hs.1 (df x.1 y.1)
        have h2:=uB d2 y x hs.2.1 (df y.1 x.1); rw [SimpleGraph.dist_comm] at h2
        exact uB (k - 1) (nX x) y (by omega) (by
         dsimp only [nX]; rw [mod_add_mod,show x.1.1+1+(k - 1) = x.1.1+d1 by omega]
         exact df x.1 y.1)
     exact ⟨⟨fun _ _ _=>[],fun _ _ _=>le_rfl,fun u _=>nX u,fun v _=>nX v⟩,
      fun u v h=>let a:=sT u v h; ⟨a.1,a.2,sT v u (by rwa [SimpleGraph.dist_comm])⟩⟩
 · let G:=completeBipartiteRegGraph n
   have hJ (u v : Bool × Fin n) : G.Adj u v ↔ u.1 ≠ v.1 :=
    ⟨fun h=>h.2.elim id Ne.symm,fun h=>⟨fun e=>h (congrArg Prod.fst e),Or.inl h⟩⟩
   let i0 : Fin n:=⟨0,by omega⟩; let i1 : Fin n:=⟨1,by omega⟩
   have aj (b : Bool) x y : G.Adj (b,x) (!b,y):=(hJ ..).2 (by simp)
   have hcn : G.Connected :=
    { preconnected:=fun u v=>if h : u.1 ≠ v.1 then ⟨.cons ((hJ u v).2 h) .nil⟩
       else ⟨.cons ((hJ u (!u.1,i0)).2 (by simp))
        (.cons ((hJ (!u.1,i0) v).2 (by simp [not_not.1 h])) .nil)⟩
      nonempty:=⟨(false,i0)⟩ }
   refine ⟨hcn,
    fun ⟨b,_⟩=>by rw [← card_neighborFinset_eq_degree,show G.neighborFinset (b,_) =
     univ.image (!b,·) by ext ⟨b',_⟩; cases b <;> cases b' <;> simp [hJ],
     card_image_of_injective _ fun _ _ h=>(Prod.mk.inj h).2,card_univ,Fintype.card_fin],
    le_antisymm (p4_t 4 (.cons (aj false i0 i0) (.cons (aj true i0 i1)
     (.cons (aj false i1 i1) (.cons (aj true i1 i0) .nil)))) le_rfl (by simp)
     ⟨by simp [i0,i1,Fin.ext_iff],by simp [i0,i1,Fin.ext_iff],
      by simp [i0,i1,Fin.ext_iff],trivial⟩)
     (by rw [SimpleGraph.egirth]; refine le_iInf₂ fun _ w=>le_iInf fun hw => ?_
         have:=hw.three_le_length; have:=(p4_X (fun h=>(hJ ..).1 h) w).2 rfl
         exact_mod_cast (by omega : 4 ≤ w.length)),
    fun d=>⟨⟨fun _ _ _=>[],fun _ _ _=>le_rfl,fun u _=>(!u.1,i0),fun v _=>(!v.1,i0)⟩,
     fun u v h=>by
      have c : u.1 = v.1:=of_not_not fun g=>by
       rw [dist_eq_one_iff_adj.2 ((hJ u v).2 g)] at h; omega
      exact ⟨(hJ ..).2 (by simp),dist_eq_one_iff_adj.2 ((hJ ..).2 (by simp [← c])),
       (hJ ..).2 (by simp),dist_eq_one_iff_adj.2 ((hJ ..).2 (by simp [c]))⟩⟩⟩
 · classical
   let q:=(n - 1)^(k - 1)
   have ha (v : V) : ∃ w,G.Adj v w:=⟨_,(p4_f hreg v ⟨0,by omega⟩).2⟩
   have rW {x x' : V} (hx : G.Adj x x') (S : Finset V)
    (hS : ∀ y ∈ S,G.dist x y = k → G.dist x' y = k - 1) :
    (S.filter (G.dist x · = k)).card ≤ q:=by
    let a:=(p4_f hreg x).symm ⟨x',hx⟩
    refine (card_le_card (t:=(p4_k a (k - 1)).image (p4_s hreg x)) fun y hy => ?_).trans
     (card_image_le.trans (p4_m a _).1.le)
    obtain ⟨yS,hd⟩:=mem_filter.1 hy
    obtain ⟨r,nb,rl⟩:=p4_ac hx (show G.dist x y = k - 1+1 by omega) (hS y yS hd)
    obtain ⟨w,hw,he⟩:=p4_R hreg x (Walk.cons hx r).reverse (p4_G _ nb)
    have wl : w.length = k:=by
     have:=(p4_b hreg x w hw).2.2; rw [he] at this
     simp only [length_reverse,length_cons,rl] at this; omega
    obtain ⟨c,hc⟩:=Option.ne_none_iff_exists'.1 (List.getLast?_eq_none_iff.not.2
     fun e : w = []=>by simp only [e,List.length_nil] at wl; omega)
    have hg:=(congrArg (fun s : Σ u,G.Walk u x=>s.2.reverse.getVert 1) he).symm.trans
     (p4_Y hreg x w hw c hc)
    simp only [reverse_reverse,getVert_cons_succ,getVert_zero] at hg
    have ca : c = a:=(p4_f hreg x).injective (Subtype.ext (by simpa [a] using hg.symm))
    exact mem_image.2 ⟨w,((p4_m a _).2 w).2 ⟨hw,by omega,ca ▸ hc⟩,
     by simp [p4_s,dif_pos hw,he]⟩
   have hO : Fintype.card V*(n*q) ≤ distPairsCard G k univ univ:=by
    rw [show distPairsCard G k univ univ = ∑ x : V,(univ.filter (G.dist x · = k)).card by
     simp only [distPairsCard,card_filter,sum_product],
     show Fintype.card V*(n*q) = ∑ _ : V,n*q by simp]
    refine sum_le_sum fun x _ => ?_
    rw [← (p4_B (n:=n) (k - 1)).1]
    refine card_le_card_of_injOn (p4_s hreg x) (fun w hw => ?_) fun w4 h₁ w5 h₂ he => ?_
    · obtain ⟨wc,wl⟩:=((p4_B _).2 w).1 (mem_coe.1 hw)
      obtain ⟨nb,pl⟩:=(p4_b hreg x w wc).2
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _,by
       simp only [p4_s,dif_pos wc]; rw [SimpleGraph.dist_comm]
       exact (p4_S hg _ nb (by omega)).trans (by omega)⟩)
    · obtain ⟨c4,l4⟩:=((p4_B _).2 w4).1 (mem_coe.1 h₁)
      obtain ⟨c5,l5⟩:=((p4_B _).2 w5).1 (mem_coe.1 h₂)
      refine p4_Q hreg x w4 c4 w5 c5 ?_
      rcases g4 : p4_b hreg x w4 c4 with ⟨⟨u4,p4⟩,n4,k4⟩
      rcases g5 : p4_b hreg x w5 c5 with ⟨⟨u5,p5⟩,n5,k5⟩
      obtain rfl : u4 = u5:=by simpa [p4_s,dif_pos c4,dif_pos c5,g4,g5] using he
      dsimp only at k4 k5 ⊢; exact congrArg (Sigma.mk _) (p4_u p4 p5 n4 n5
       (lt_of_le_of_lt (by exact_mod_cast (by omega : p4.length+p5.length ≤ 2*k)) hg))
   have hC (rs : List (Finset V × Finset V)) (tQ : ∀ R ∈ rs,IsTerminalRect G k R.1 R.2)
    (aR : (rs.map fun R=>R.1.card*R.2.card).sum = Fintype.card V*Fintype.card V)
    (hdp : (rs.map fun R=>distPairsCard G k R.1 R.2).sum = distPairsCard G k univ univ) :
    n^2 ≤ rs.length:=by
    let f (i : Fin rs.length):=Real.sqrt (rs[i.1].1.card*rs[i.1].2.card : ℕ)
    have lS (g : Finset V × Finset V → ℕ) : ∑ i : Fin rs.length,g rs[i.1] = (rs.map g).sum:=by
     rw [← List.sum_ofFn]; exact congrArg List.sum (List.ext_getElem (by simp) fun _ _ _=>by simp)
    have sE : ((Fintype.card V*(n*q) : ℕ) : ℝ) ≤ (∑ i,f i)*q :=
     (show _ ≤ ∑ i : Fin rs.length,(distPairsCard G k rs[i.1].1 rs[i.1].2 : ℝ) by
      exact_mod_cast hO.trans (hdp ▸ (lS _).symm.le)).trans (by
      rw [sum_mul]; refine sum_le_sum fun i _=>le_of_sq_le_sq ?_
       (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
      obtain ⟨hA,hB⟩:=tQ _ (List.getElem_mem i.2)
      have cA : distPairsCard G k rs[i.1].1 rs[i.1].2 ≤ rs[i.1].1.card*q:=by
       rw [show distPairsCard G k rs[i.1].1 rs[i.1].2 =
        ∑ x ∈ rs[i.1].1,(rs[i.1].2.filter (G.dist x · = k)).card by
         simp only [distPairsCard,card_filter,sum_product]]
       exact (sum_le_sum fun x hx=>let ⟨_,a,c⟩:=hA x hx; rW a _ c).trans (by simp)
      have cB : distPairsCard G k rs[i.1].1 rs[i.1].2 ≤ rs[i.1].2.card*q:=by
       rw [show distPairsCard G k rs[i.1].1 rs[i.1].2 =
        ∑ y ∈ rs[i.1].2,(rs[i.1].1.filter (G.dist y · = k)).card by
         simp only [distPairsCard,card_filter,sum_product_right,SimpleGraph.dist_comm]]
       exact (sum_le_sum fun y hy=>let ⟨_,a,c⟩:=hB y hy; rW a _ fun x hx d =>
        c x hx (by rwa [SimpleGraph.dist_comm])).trans (by simp)
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      exact_mod_cast (by simpa only [sq] using (Nat.mul_le_mul cA cB).trans_eq (by ring) :
       distPairsCard G k rs[i.1].1 rs[i.1].2^2 ≤ rs[i.1].1.card*rs[i.1].2.card*q^2))
    have nN : (Fintype.card V : ℝ)*n ≤ ∑ i,f i:=le_of_mul_le_mul_right
     (by simpa only [Nat.cast_mul,← mul_assoc] using sE)
     (Nat.cast_pos.2 (Nat.pow_pos (by omega) : 0 < q))
    have cS:=sum_mul_sq_le_sq_mul_sq univ f fun _=>(1 : ℝ)
    rw [(sum_congr rfl fun _ _=>Real.sq_sqrt (Nat.cast_nonneg _)).trans
     (by rw [sq]; exact_mod_cast (lS _).trans aR : _ = (Fintype.card V : ℝ)^2)] at cS
    have hn2 : (n : ℝ)^2 ≤ rs.length:=le_of_mul_le_mul_left (a:=(Fintype.card V : ℝ)^2)
     (by rw [← mul_pow]; exact (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) nN 2).trans (by simpa using cS))
     (sq_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos))
    exact_mod_cast hn2
   refine ⟨fun T hT => ?_,fun d L P hP => ?_⟩
   · have lG:=Real.logb_le_logb_of_le (b:=2) (by norm_num)
      (sq_pos_of_pos (Nat.cast_pos.2 (by omega))) (show (n : ℝ)^2 ≤ 2^T.depth by
       exact_mod_cast (hC (p4_g T univ univ)
        (p4_I ha T _ _ fun x _ y _ d=>hT x y d)
        (by simpa [card_product] using p4_y (fun _=>True) T univ univ)
        (by simp only [distPairsCard]
            exact p4_y (fun xy=>G.dist xy.1 xy.2 = k) T univ univ)).trans (p4_H T ..))
     rwa [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one,
      Nat.cast_ofNat] at lG
   · let S:=Fintype.piFinset fun _ : Fin d=>p4_r L
     let pf (f : Fin d → List Bool) r (hr : r ≤ d) :=
      ofFn fun i : Fin r=>f ⟨i.1,i.2.trans_le hr⟩
     let tf x y (t : Fin d) :=
      P.send t (if t.1 % 2 = 0 then x else y) (protocolTranscript P x y t.1)
     let rS (p : ℕ → Prop) [DecidablePred p] (f : Fin d → List Bool):=univ.filter fun v : V =>
      ∀ t : Fin d,p t.1 → f t = P.send t v (pf f t.1 t.2.le)
     have iF (f : Fin d → List Bool) x y :
      (x ∈ rS (· % 2 = 0) f ∧ y ∈ rS (· % 2 ≠ 0) f) ↔ f = tf x y :=
      ⟨fun ⟨hA,hB⟩=>funext fun ⟨r,hr⟩=>by
       induction r using Nat.strong_induction_on with
       | h r ih =>
        have e : pf f r hr.le = protocolTranscript P x y r:=(congrArg ofFn
         (funext fun i : Fin r=>ih i.1 i.2 (i.2.trans hr))).trans (p4_z P x y r hr.le).symm
        by_cases g : r % 2 = 0
        · simpa [tf,g,e] using (mem_filter.1 hA).2 ⟨r,hr⟩ g
        · simpa [tf,g,e] using (mem_filter.1 hB).2 ⟨r,hr⟩ g,
       fun e=>e ▸ ⟨mem_filter.2 ⟨mem_univ _,fun t h=>by simp [tf,h,← p4_z,pf]⟩,
        mem_filter.2 ⟨mem_univ _,fun t h=>by simp [tf,h,← p4_z,pf]⟩⟩⟩
     have pT (p : V × V → Prop) [DecidablePred p] :
      ∑ f ∈ S,((rS (· % 2 = 0) f ×ˢ rS (· % 2 ≠ 0) f).filter p).card =
       ((univ ×ˢ univ : Finset (V × V)).filter p).card:=by
      rw [← card_biUnion fun _ _ _ _ hn=>disjoint_left.2 fun _ m₁ m₂ =>
       hn (((iF ..).1 (mem_product.1 (mem_filter.1 m₁).1)).trans
        ((iF ..).1 (mem_product.1 (mem_filter.1 m₂).1)).symm)]
      congr 1; ext ⟨x,y⟩; simp only [mem_biUnion,mem_filter,mem_product,mem_univ,true_and,iF]
      exact ⟨fun ⟨_,_,_,h⟩=>h,fun h =>
       ⟨_,Fintype.mem_piFinset.2 fun _=>(p4_3 L).2 _ (P.send_length_le ..),rfl,h⟩⟩
     refine (hC (S.toList.map fun f=>(rS (· % 2 = 0) f,rS (· % 2 ≠ 0) f))
      (fun R hR=>let ⟨f,_,e⟩:=List.mem_map.1 hR; e ▸ p4_aa ha (P.outA · (ofFn f))
       (P.outB · (ofFn f)) fun x hx y hy hd=>by
        rw [show ofFn f = protocolTranscript P x y d by
         rw [(iF f x y).1 ⟨hx,hy⟩,p4_z P x y d le_rfl]]
        exact hP x y hd)
      (by simp only [List.map_map,comp_def,sum_map_toList]
          simpa [card_product] using pT fun _=>True)
      (by simp only [List.map_map,comp_def,sum_map_toList,distPairsCard]
          exact pT fun xy=>G.dist xy.1 xy.2 = k)).trans
      (by simpa [S,Fintype.card_piFinset] using Nat.pow_le_pow_left (p4_3 L).1 d)
private lemma p4_A {m : ℕ} (v : Fin m → ZMod 2) : v + v = 0 :=
 funext fun j=>by change v j+v j = 0; rw [← two_mul,show (2 : ZMod 2) = 0 from rfl,zero_mul]
private lemma p4_aj {n m : ℕ} (g : Fin n → Fin m → ZMod 2) (S T : Finset (Fin n)) :
 S.sum g + T.sum g = (symmDiff S T).sum g := by
 have u (A B : Finset (Fin n)) : A.sum g = (A \ B).sum g+(A ∩ B).sum g:=by
  rw [← sum_union (Finset.disjoint_sdiff_inter A B),sdiff_union_inter]
 rw [u S T,u T S,inter_comm T S,symmDiff_def,sup_eq_union,sum_union disjoint_sdiff_sdiff,
  show (S \ T).sum g+(S ∩ T).sum g+((T \ S).sum g+(S ∩ T).sum g) =
   (S \ T).sum g+(T \ S).sum g+((S ∩ T).sum g+(S ∩ T).sum g) by abel,p4_A,add_zero]
private lemma p4_C {n m t : ℕ} {g : Fin n → Fin m → ZMod 2} (hb : IsBoundedLinearIndependent t g)
 {S T : Finset (Fin n)} (hc : S.card + T.card ≤ t) (he : S.sum g = T.sum g) : S = T :=
 of_not_not fun hn=>hb (symmDiff S T) (nonempty_iff_ne_empty.2 (hn ∘ symmDiff_eq_bot.1))
  (symmDiff_def S T ▸ (card_union_le ..).trans
   ((add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset)).trans hc))
  (by rw [← p4_aj,he,p4_A])

open scoped Classical in
/-- `F_2` Cayley-quotient construction of connected `n`-regular `k`-local `n`-hypercubes from
`(2 * k + 1)`-wise linearly independent spanning generators (Kardes and Rossman, Definition 6.3 and
Proposition 6.4) with Hamming sphere-packing and two-round syndrome bounds, together with an
explicit exponential-compression binary BCH family of dimension `m <= 1 + k * t` for every `t >= 1`
and `k >= 1` (`n = 2 ^ t - 1`) over `GaloisField 2 t`. -/
theorem k_local_hypercube_and_bch_cayley_quotients :
    (∀ (n m k : ℕ) (g : Fin n → Fin m → ZMod 2),
      1 ≤ n → 1 ≤ k →
      IsBoundedLinearIndependent (2 * k + 1) g →
      Submodule.span (ZMod 2) (Set.range g) = ⊤ →
        (f2CayleyGraph g).Connected ∧
        (f2CayleyGraph g).IsRegularOfDegree n ∧
        IsKLocalHypercube (f2CayleyGraph g) n k ∧
        (Finset.range (k + 1)).sum (fun j => Nat.choose n j) ≤ 2 ^ m ∧
        (∃ P : AsymTwoRoundProtocol (Fin m → ZMod 2) (2 ^ m) n,
          SolvesAsymTwoRound (f2CayleyGraph g) k P) ∧
        (∃ T : BinaryGraphProtocol (Fin m → ZMod 2),
          T.rounds ≤ 2 ∧ T.depth ≤ m + Nat.clog 2 n ∧
          SolvesBinaryGraphDist (f2CayleyGraph g) k T)) ∧
    (∀ t k : ℕ, 1 ≤ t → 1 ≤ k →
      let n : ℕ := 2 ^ t - 1
      ∃ (m : ℕ) (g : Fin n → Fin m → ZMod 2),
        m ≤ 1 + k * t ∧
        IsBoundedLinearIndependent (2 * k + 1) g ∧
        Submodule.span (ZMod 2) (Set.range g) = ⊤ ∧
        (f2CayleyGraph g).Connected ∧
        (f2CayleyGraph g).IsRegularOfDegree n ∧
        IsKLocalHypercube (f2CayleyGraph g) n k ∧
        Fintype.card (Fin m → ZMod 2) ≤ 2 * (n + 1) ^ k ∧
        ∃ T : BinaryGraphProtocol (Fin m → ZMod 2),
          T.rounds ≤ 2 ∧ T.depth ≤ 1 + (k + 1) * t ∧
          SolvesBinaryGraphDist (f2CayleyGraph g) k T) := by
 refine (fun {A B : Prop} (h : A) (f : A → B)=>(⟨h,f h⟩ : A ∧ B))
  (fun n m k g hn hk hb sP => ?_) fun hC t k ht hk => ?_
 · let G:=f2CayleyGraph g
   have hJ x y : G.Adj x y ↔ ∃ i,y = x+g i :=
    ⟨fun ⟨_,h⟩=>h.elim id fun ⟨i,hi⟩=>⟨i,by rw [hi,add_assoc,p4_A,add_zero]⟩,
     fun ⟨i,hi⟩=>⟨fun e=>hb {i} (singleton_nonempty i) (by simp)
      (by simpa [e] using hi.symm),Or.inl ⟨i,hi⟩⟩⟩
   have sH z : ∀ {x y},G.Reachable x y → G.Reachable (z+x) (z+y):=by
    rintro _ _ ⟨p⟩; induction p with
    | nil=>exact .rfl
    | cons h _ ih =>
     obtain ⟨i,rfl⟩:=(hJ ..).1 h
     exact Reachable.trans ⟨.cons ((hJ ..).2 ⟨i,by abel⟩) .nil⟩ ih
   have hK : G.Connected :=
    { preconnected:=fun u v =>
       let r w : G.Reachable 0 w:=span_induction (p:=fun w _=>G.Reachable 0 w)
        (fun _ h=>by rcases h with ⟨i,rfl⟩; exact ⟨.cons ((hJ ..).2 ⟨i,by simp⟩) .nil⟩)
        .rfl (fun x y _ _ hx hy=>hx.trans (by simpa using sH x (x:=0) hy))
        (fun c x _ hx=>by
         fin_cases c; exacts [(zero_smul (ZMod 2) x).symm ▸ .rfl,(one_smul (ZMod 2) x).symm ▸ hx])
        (sP ▸ mem_top)
       (r u).symm.trans (r v)
      nonempty:=⟨0⟩ }
   have lE v (S : Finset (Fin n)) : G.edist v (v+S.sum g) ≤ S.card:=by
    induction S using Finset.induction_on with
    | empty=>simp
    | insert i S hi ih =>
     rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
     exact (SimpleGraph.edist_triangle (v:=v+S.sum g)).trans (add_le_add ih
      (by simpa using edist_le (.cons ((hJ ..).2 ⟨i,by abel⟩) .nil)))
   have wS {v u} (p : G.Walk v u) : ∃ S : Finset (Fin n),S.card ≤ p.length ∧ u = v+S.sum g:=by
    induction p with
    | nil=>exact ⟨∅,by simp,by simp⟩
    | cons h _ ih =>
     obtain ⟨i,rfl⟩:=(hJ ..).1 h; obtain ⟨S,hc,rfl⟩:=ih
     refine ⟨symmDiff {i} S,?_,by rw [← p4_aj,sum_singleton,add_assoc]⟩
     rw [symmDiff_def]; refine (card_union_le ..).trans ?_
     have:=(card_le_card (sdiff_subset (s:={i}) (t:=S))).trans (card_singleton i).le
     have:=card_le_card (sdiff_subset (s:=S) (t:={i})); simp only [length_cons]; omega
   have sD v (S : Finset (Fin n)) (hS : S.card ≤ k) : G.dist v (v+S.sum g) = S.card:=by
    suffices G.edist v (v+S.sum g) = S.card by simp [SimpleGraph.dist,this]
    refine le_antisymm (lE v S) ?_
    obtain ⟨p,hp⟩:=exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) (lE v S))
    obtain ⟨T,hT,he⟩:=wS p; have:=Nat.cast_le.1 (hp ▸ lE v S)
    rw [← hp]; exact Nat.cast_le.2 (p4_C hb (by omega) (add_left_cancel he) ▸ hT)
   have cW : Fintype.card (Fin m → ZMod 2) = 2^m:=by simp [Fintype.card_pi,ZMod.card]
   let eV : (Fin m → ZMod 2) ≃ Fin (2^m):=equivOfCardEq (by simp [cW])
   let pk x y : Fin n :=
    if h : ∃ (S : Finset (Fin n)) (i : Fin n),S.card = k ∧ y = x+S.sum g ∧ i ∈ S then
     h.choose_spec.choose else ⟨0,by omega⟩
   let P : AsymTwoRoundProtocol (Fin m → ZMod 2) (2^m) n :=
    ⟨eV,fun y m=>pk (eV.symm m) y,fun x i=>x+g i,fun y m=>y+g (pk (eV.symm m) y)⟩
   have hP : SolvesAsymTwoRound G k P:=fun x y xY=>by
    obtain ⟨p,hp⟩:=(hK.preconnected x y).exists_walk_length_eq_dist
    obtain ⟨S7,sC,y0⟩:=wS p
    have sK:=(sD x S7 (sC.trans (hp.trans xY).le)).symm.trans (y0 ▸ xY)
    obtain ⟨i7,i0⟩:=card_pos.1 (show 0 < S7.card by omega)
    have hx : ∃ (S : Finset (Fin n)) (i : Fin n),S.card = k ∧ y = x+S.sum g ∧ i ∈ S :=
     ⟨S7,i7,sK,y0,i0⟩
    obtain ⟨k9,y9,i9⟩:=hx.choose_spec.choose_spec
    set i:=hx.choose_spec.choose; set S:=hx.choose
    simp only [P,IsValidDistOutput,Equiv.symm_apply_apply,show pk x y = i from dif_pos hx]
    have eR : (S.erase i).card = k - 1:=by rw [card_erase_of_mem i9,k9]
    have he:=(add_sum_erase _ g i9).symm
    exact ⟨(hJ ..).2 ⟨i,rfl⟩,by rw [y9,he,← add_assoc,sD _ _ (by omega),eR],
     (hJ ..).2 ⟨i,rfl⟩,by rw [show x = y+g i+(S.erase i).sum g by
      rw [y9,he,show x+(g i+(S.erase i).sum g)+g i+(S.erase i).sum g =
       x+(g i+g i)+((S.erase i).sum g+(S.erase i).sum g) by abel,p4_A,p4_A]; simp,
      sD _ _ (by omega),eR]⟩
   obtain ⟨T,hr,hd,hs⟩:=p4_W (Nat.pow_pos (by omega)) (by omega) P hP
   refine ⟨hK,fun x=>by
    rw [← card_neighborFinset_eq_degree,show G.neighborFinset x = univ.image (x+g ·) by
     ext; simp [hJ,eq_comm],card_image_of_injective _ fun i j h=>singleton_injective
     (p4_C hb (S:={i}) (T:={j}) (by simp only [card_singleton]; omega)
      (by simpa using add_left_cancel h)),card_univ,Fintype.card_fin],
    fun v => ?_,?_,⟨P,hP⟩,T,hr,by rwa [Nat.clog_pow 2 m (by omega)] at hd,hs⟩
   · let eq:=(Equiv.ofBijective (fun s : { s : Finset (Fin n) // s.card ≤ k } =>
      (⟨v+s.1.sum g,(lE v s.1).trans (Nat.cast_le.2 s.2)⟩ : closedBallSet G v k))
      ⟨fun s t h=>Subtype.ext (p4_C hb (by have:=s.2; have:=t.2; omega)
       (add_left_cancel (congrArg Subtype.val h))),fun ⟨u,hu⟩=>by
       obtain ⟨p,hp⟩:=exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hu)
       obtain ⟨S,hS,rfl⟩:=wS p
       exact ⟨⟨S,hS.trans (Nat.cast_le.1 (by change G.edist v _ ≤ _ at hu; rwa [← hp] at hu))⟩,
        rfl⟩⟩).symm
     refine ⟨{ toEquiv:=eq,map_rel_iff' := fun {a b} => ?_ },fun u hu=>by
      rw [eq.injective ((eq.apply_symm_apply ⟨∅,Nat.zero_le k⟩).trans (Subtype.ext hu).symm).symm]
      change v+(∅ : Finset _).sum g = v; simp⟩
     obtain ⟨s,rfl⟩:=eq.symm.surjective a; obtain ⟨t,rfl⟩:=eq.symm.surjective b
     simp only [induce_adj,hammingBallGraph,fromRel_adj]
     rw [eq.apply_symm_apply,eq.apply_symm_apply]
     change (s ≠ t ∧ ((∃ i ∉ s.1,t.1 = insert i s.1) ∨ ∃ i ∉ t.1,s.1 = insert i t.1)) ↔
      G.Adj (v+s.1.sum g) (v+t.1.sum g)
     rw [hJ]; refine ⟨fun ⟨_,h⟩=>h.elim (fun ⟨i,hs,ht⟩=>⟨i,by rw [ht,sum_insert hs]; abel⟩)
      fun ⟨i,ht,hs⟩=>⟨i,by rw [hs,sum_insert ht,show v+(g i+t.1.sum g)+g i =
       v+t.1.sum g+(g i+g i) by abel,p4_A,add_zero]⟩,fun ⟨i,hi⟩ => ?_⟩
     have sG : t.1.sum g = g i+s.1.sum g :=
      add_left_cancel (a:=v) (by simpa only [add_assoc,add_comm (g i)] using hi)
     by_cases hs : i ∈ s.1
     · have he : t.1 = s.1.erase i:=p4_C hb
        (by have:=s.2; have:=t.2; have:=card_erase_le (s:=s.1) (a:=i); omega)
        (by rw [sG,← add_sum_erase _ _ hs,← add_assoc,p4_A,zero_add])
       exact ⟨fun e=>notMem_erase i s.1 (he ▸ e ▸ hs),
        Or.inr ⟨i,he ▸ notMem_erase i s.1,by rw [he,insert_erase hs]⟩⟩
     · have he : t.1 = insert i s.1:=p4_C hb
        (by have:=s.2; have:=t.2; have:=card_insert_le i s.1; omega) (by rwa [sum_insert hs])
       exact ⟨fun e=>hs (e.symm ▸ he ▸ mem_insert_self i s.1),Or.inl ⟨i,hs,he⟩⟩
   · have:=cW ▸ card_le_of_injective (fun s : { s : Finset (Fin n) // s.card ≤ k } =>
      s.1.sum g) fun s t h=>Subtype.ext (p4_C hb (by have:=s.2; have:=t.2; omega) h)
     rwa [Fintype.card_subtype,show (univ.filter fun s : Finset (Fin n)=>s.card ≤ k) =
      (range (k+1)).biUnion (powersetCard · univ) by ext; simp [mem_powersetCard],
      card_biUnion fun _ _ _ _ h=>disjoint_left.2 fun _ a b =>
       h ((mem_powersetCard.1 a).2.symm.trans (mem_powersetCard.1 b).2),
      show (∑ j ∈ range (k+1),(powersetCard j (univ : Finset (Fin n))).card) =
       (range (k+1)).sum (Nat.choose n) by simp [card_powersetCard]] at this
 · intro n
   have t2 : 2 ≤ 2^t:=le_self_pow₀ (by omega) (by omega)
   have _ : Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
   let K:=GaloisField 2 t; let _:=Fintype.ofFinite K
   have cK : Fintype.card K = 2^t :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 t (by omega))
   have zK : (2 : K) = 0:=by
    simpa only [map_ofNat,map_zero] using
     congrArg (algebraMap (ZMod 2) K) (show (2 : ZMod 2) = 0 from rfl)
   have sQ (S : Finset (Fin n)) (f : Fin n → K) : (∑ i ∈ S,f i)^2 = ∑ i ∈ S,f i^2:=by
    induction S using Finset.induction_on with
    | empty=>simp
    | insert a S ha ih=>rw [sum_insert ha,sum_insert ha,add_sq,ih,zK]; ring
   let α : Fin n ≃ { x : K // x ≠ 0 } :=
    equivOfCardEq (by simp [card_subtype_compl,cK,n])
   let r0 (i : Fin n) : ZMod 2 × (Fin k → K):=(1,fun j=>(α i).1^(2*j.1+1))
   let W:=span (ZMod 2) (Set.range r0); let m:=finrank (ZMod 2) W
   have hm : m ≤ 1+k*t:=(Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 (by
    rw [show 2^m = Nat.card W by
     simpa [m,Nat.card_zmod] using (natCard_eq_pow_finrank (K:=ZMod 2) (V:=W)).symm,
     show 2^(1+k*t) = Nat.card (ZMod 2 × (Fin k → K)) by
      rw [Nat.card_eq_fintype_card,card_prod,ZMod.card,Fintype.card_pi_const,cK,
       ← pow_mul,pow_add,pow_one,mul_comm t k]]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
   let φ := (finBasis (ZMod 2) W).equivFun
   let r1 (i : Fin n) : W:=⟨r0 i,subset_span ⟨i,rfl⟩⟩
   let g i : Fin m → ZMod 2 := φ (r1 i)
   have hb : IsBoundedLinearIndependent (2*k+1) g:=fun S nE sC gS=>by
    have h0 : S.sum r1 = 0 := φ.injective (by rw [map_sum,map_zero]; exact gS)
    have hs : S.sum r0 = 0:=by simpa [r1] using congrArg Subtype.val h0
    have eV : 2 ∣ S.card:=(ZMod.natCast_eq_zero_iff S.card 2).1
     (by simpa [r0,Prod.fst_sum] using congrArg Prod.fst hs)
    have pW : ∀ r,1 ≤ r → r ≤ 2*k → ∑ i ∈ S,(α i).1^r = 0:=fun r=>by
     induction r using Nat.strong_induction_on with
     | h r ih =>
      intro h1 h2; by_cases hp : r % 2 = 1
      · have:=congrFun (congrArg Prod.snd hs) ⟨r / 2,by omega⟩
        rw [Prod.snd_sum,Finset.sum_apply] at this
        simpa [r0,show 2*(r / 2)+1 = r by omega] using this
      · have:=sQ S fun i=>(α i).1^(r / 2)
        rw [ih (r / 2) (by omega) (by omega) (by omega),zero_pow (by omega)] at this
        exact (sum_congr rfl fun _ _=>by rw [← pow_mul,show r / 2*2 = r by omega]).trans
         this.symm
    obtain ⟨i7,i0⟩:=nE
    let Q : Polynomial K:=X * ∏ j ∈ S.erase i7,(X - C (α j).1)
    have qD : Q.natDegree < S.card+1:=Nat.lt_succ_of_le (natDegree_mul_le.trans (by
     have : (∏ j ∈ S.erase i7,(X - C (α j).1)).natDegree ≤ (S.erase i7).card :=
      (natDegree_prod_le ..).trans ((sum_le_sum fun _ _=>(natDegree_X_sub_C _).le).trans
       (by simp))
     have:=card_erase_add_one i0; simp only [natDegree_X] at *; omega))
    have h0 : ∑ i ∈ S,Q.eval (α i).1 = 0 :=
     ((sum_congr rfl fun _ _=>eval_eq_sum_range' qD _).trans
      (sum_comm.trans (sum_congr rfl fun _ _=>(mul_sum ..).symm))).trans
      (sum_eq_zero fun r hr=>by cases r with
       | zero=>simp [Q]
       | succ r=>rw [pW (r+1) (by omega) (by have:=mem_range.1 hr; omega),mul_zero])
    rw [← add_sum_erase _ _ i0,sum_eq_zero fun i hi=>by
     simp only [Q,eval_mul,eval_prod]; exact mul_eq_zero_of_right _ (prod_eq_zero hi (by simp)),
     add_zero] at h0
    simp only [Q,eval_mul,eval_X,eval_prod,eval_sub,eval_C] at h0
    exact mul_ne_zero (α i7).2 (prod_ne_zero_iff.2 fun j hj=>sub_ne_zero.2 fun e =>
     (mem_erase.1 hj).1 (α.injective (Subtype.ext e)).symm) h0
   have sP : span (ZMod 2) (Set.range g) = ⊤ := eq_top_iff.2 fun v _=>by
    obtain ⟨w,rfl⟩ := φ.surjective v
    obtain ⟨w',hw',he⟩:=mem_map.1 (by
     rw [map_span,show W.subtype '' Set.range r1 = Set.range r0 by ext; simp [r1]]
     exact w.2 : (w : ZMod 2 × (Fin k → K)) ∈ map W.subtype (span (ZMod 2) (Set.range r1)))
    rw [show g = (φ : W →ₗ[ZMod 2] _) ∘ r1 from rfl,Set.range_comp,← map_span]
    exact mem_map.2 ⟨w,Subtype.ext he ▸ hw',rfl⟩
   obtain ⟨hc,rG,lC,_,_,T,tR,tD,tS⟩:=hC n m k g (by omega) hk hb sP
   refine ⟨m,g,hm,hb,sP,hc,rG,lC,?_,T,tR,tD.trans ?_,tS⟩
   · simpa [Fintype.card_pi,ZMod.card,show 2*(n+1)^k = 2^(1+k*t) by
      rw [show n+1 = 2^t by omega,← pow_mul,pow_add,pow_one,mul_comm t k]] using
      pow_le_pow_right (by omega : 1 ≤ 2) hm
   · have:=(Nat.clog_le_iff_le_pow (by omega)).2 (by omega : n ≤ 2^t); linarith

end

end Arxiv260901759

end
