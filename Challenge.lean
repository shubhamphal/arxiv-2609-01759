module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
        HasSpectralBound G₀ (3 * (2 * (r : ℝ)) ^ ((3 : ℝ) / 4) + 2)) := by
  sorry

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
      HasSpectralBound G (4 * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Arxiv260901759

end
