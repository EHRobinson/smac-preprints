import Mathlib

/-!
# ARXC-30055, Problem 3.7 (van Dam–Koolen–Xia, Problem 2.2): a connected bipartite graph
with exactly four distinct eigenvalues and five distinct valencies.

The graph has 92 vertices `Fin 46 ⊕ Fin 46`, biadjacency matrix `N` (46 × 46, rows stored
as bit masks), spectrum `{20, 3, -3, -20}` and degree set `{10, 13, 18, 34, 45}`.
Certificate: `N Nᵀ = 9 I + w wᵀ`, `Nᵀ N = 9 I + w' w'ᵀ`, `N w' = 20 w`, `Nᵀ w = 20 w'`,
`w ⬝ w = w' ⬝ w' = 391`; all finite identities are checked by the kernel (`decide +kernel`).
-/

open Matrix

namespace US30055

def masks : List ℕ := [206561871363, 59268265111039, 52076208118783, 40975600601088, 53482558099968, 40993464329216, 46261376010240, 40970078949888, 46267115840512, 53500511930368, 51607368367966, 63633257660149, 44806114902100, 44812634161418, 53952343703636, 41926473547937, 41979029487700, 44865266647201, 54004995326218, 69877909863662, 69868111915933, 35704600045708, 39042460816524, 39052258617617, 39071854445154, 65980495603810, 65990293537420, 66009889379601, 65352180030968, 60335630793720, 55250481387527, 40200963692600, 45217437852216, 55250501551160, 40200915961280, 45217457969600, 55250529166272, 70347063554486, 70333016568173, 35195683082020, 35220110733385, 35195717972114, 35206006862116, 35195672297545, 35206018072722, 35220145799460]

def wl : List ℕ := [1, 5, 5, 2, 2, 2, 2, 2, 2, 2, 5, 5, 2, 2, 2, 2, 2, 2, 2, 5, 5, 2, 2, 2, 2, 2, 2, 2, 5, 5, 2, 2, 2, 2, 2, 2, 2, 5, 5, 2, 2, 2, 2, 2, 2, 2]

def wl' : List ℕ := [2, 2, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 6]

/-- Biadjacency matrix entry (0 or 1). -/
def nb (i j : Fin 46) : ℕ := (masks.getD i 0 >>> (j : ℕ)) % 2
def wv (i : Fin 46) : ℕ := wl.getD i 0
def wv' (i : Fin 46) : ℕ := wl'.getD i 0

/-! ## Finite identities checked by the kernel -/

set_option maxRecDepth 100000

theorem gram : ∀ i j : Fin 46,
    (∑ k, nb i k * nb j k) = (if i = j then 9 else 0) + wv i * wv j := by decide +kernel
theorem gram' : ∀ i j : Fin 46,
    (∑ k, nb k i * nb k j) = (if i = j then 9 else 0) + wv' i * wv' j := by decide +kernel
theorem perron : ∀ i : Fin 46, (∑ k, nb i k * wv' k) = 20 * wv i := by decide +kernel
theorem perron' : ∀ j : Fin 46, (∑ k, nb k j * wv k) = 20 * wv' j := by decide +kernel
theorem wnorm : (∑ k, wv k * wv k) = 391 := by decide +kernel
theorem wnorm' : (∑ k, wv' k * wv' k) = 391 := by decide +kernel
theorem nb_le : ∀ i j : Fin 46, nb i j ≤ 1 := by decide +kernel
theorem rowdeg : ∀ i : Fin 46, (∑ j, nb i j) ∈ ({10, 13, 34} : Finset ℕ) := by decide +kernel
theorem coldeg : ∀ j : Fin 46, (∑ i, nb i j) ∈ ({13, 18, 45} : Finset ℕ) := by decide +kernel
theorem rowdeg_vals : (∑ j, nb 0 j) = 10 ∧ (∑ j, nb 3 j) = 13 ∧ (∑ j, nb 1 j) = 34 := by
  decide +kernel
theorem coldeg_vals : (∑ i, nb i 2) = 18 ∧ (∑ i, nb i 45) = 45 := by decide +kernel
theorem meet0 : ∀ i : Fin 46, ∃ j, nb i j = 1 ∧ nb 0 j = 1 := by decide +kernel
theorem colpos : ∀ j : Fin 46, ∃ i, nb i j = 1 := by decide +kernel
theorem w34 : wv 3 = 2 ∧ wv 4 = 2 := by decide +kernel

/-! ## Real matrices -/

noncomputable def N : Matrix (Fin 46) (Fin 46) ℝ := fun i j => (nb i j : ℝ)
noncomputable def w : Fin 46 → ℝ := fun i => (wv i : ℝ)
noncomputable def w' : Fin 46 → ℝ := fun i => (wv' i : ℝ)

theorem N_mul_Nt : N * Nᵀ = (9 : ℝ) • (1 : Matrix (Fin 46) (Fin 46) ℝ) + vecMulVec w w := by
  ext i j
  have h := congrArg (fun n : ℕ => (n : ℝ)) (gram i j)
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add] at h
  have e : ((N * Nᵀ : Matrix (Fin 46) (Fin 46) ℝ)) i j = ∑ k, (nb i k : ℝ) * nb j k := by
    simp [Matrix.mul_apply, transpose_apply, N]
  rw [e, h]
  by_cases hij : i = j
  · subst hij; simp [vecMulVec_apply, w]
  · simp [hij, vecMulVec_apply, w, Matrix.one_apply_ne hij]

theorem Nt_mul_N : Nᵀ * N = (9 : ℝ) • (1 : Matrix (Fin 46) (Fin 46) ℝ) + vecMulVec w' w' := by
  ext i j
  have h := congrArg (fun n : ℕ => (n : ℝ)) (gram' i j)
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add] at h
  have e : ((Nᵀ * N : Matrix (Fin 46) (Fin 46) ℝ)) i j = ∑ k, (nb k i : ℝ) * nb k j := by
    simp [Matrix.mul_apply, transpose_apply, N]
  rw [e, h]
  by_cases hij : i = j
  · subst hij; simp [vecMulVec_apply, w']
  · simp [hij, vecMulVec_apply, w', Matrix.one_apply_ne hij]

theorem N_mulVec_w' : N *ᵥ w' = (20 : ℝ) • w := by
  ext i
  have h := congrArg (fun n : ℕ => (n : ℝ)) (perron i)
  simp only [Nat.cast_sum, Nat.cast_mul] at h
  simpa [mulVec, dotProduct, N, w, w'] using h

theorem Nt_mulVec_w : Nᵀ *ᵥ w = (20 : ℝ) • w' := by
  ext j
  have h := congrArg (fun n : ℕ => (n : ℝ)) (perron' j)
  simp only [Nat.cast_sum, Nat.cast_mul] at h
  simpa [mulVec, dotProduct, N, w, w'] using h

theorem w_dot_w : w ⬝ᵥ w = 391 := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) wnorm
  simp only [Nat.cast_sum, Nat.cast_mul] at h
  simpa [dotProduct, w] using h

theorem w'_dot_w' : w' ⬝ᵥ w' = 391 := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) wnorm'
  simp only [Nat.cast_sum, Nat.cast_mul] at h
  simpa [dotProduct, w'] using h

theorem NNt_mulVec (x : Fin 46 → ℝ) : N *ᵥ (Nᵀ *ᵥ x) = (9 : ℝ) • x + (w ⬝ᵥ x) • w := by
  rw [mulVec_mulVec, N_mul_Nt, add_mulVec, vecMulVec_mulVec]
  simp [smul_mulVec, one_mulVec]

theorem NtN_mulVec (y : Fin 46 → ℝ) : Nᵀ *ᵥ (N *ᵥ y) = (9 : ℝ) • y + (w' ⬝ᵥ y) • w' := by
  rw [mulVec_mulVec, Nt_mul_N, add_mulVec, vecMulVec_mulVec]
  simp [smul_mulVec, one_mulVec]

/-! ## The graph -/

def adj : Fin 46 ⊕ Fin 46 → Fin 46 ⊕ Fin 46 → Prop
  | .inl i, .inr j => nb i j = 1
  | .inr j, .inl i => nb i j = 1
  | _, _ => False

instance : DecidableRel adj
  | .inl i, .inr j => inferInstanceAs (Decidable (nb i j = 1))
  | .inr j, .inl i => inferInstanceAs (Decidable (nb i j = 1))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- The witness graph on 92 vertices. -/
def G : SimpleGraph (Fin 46 ⊕ Fin 46) where
  Adj := adj
  symm := by
    first
    | exact ⟨by rintro (a | a) (b | b) h <;> simp_all [adj]⟩
    | (rintro (a | a) (b | b) h <;> simp_all [adj])
  loopless := by
    first
    | exact ⟨by rintro (a | a) h <;> simp_all [adj]⟩
    | (rintro (a | a) h <;> simp_all [adj])

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel adj)

theorem ite_nb (i j : Fin 46) {R : Type*} [Semiring R] :
    (if nb i j = 1 then (1 : R) else 0) = (nb i j : R) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (nb_le i j) with h | h <;> simp [h]

theorem adjMatrix_eq {R : Type*} [Semiring R] :
    G.adjMatrix R = fromBlocks 0 (Matrix.of fun i j => (nb i j : R))
      (Matrix.of fun i j => (nb j i : R)) 0 := by
  ext (a | a) (b | b) <;> simp only [SimpleGraph.adjMatrix_apply] <;>
    simp [G, adj, fromBlocks] <;> exact ite_nb _ _

theorem adjMatrix_real : G.adjMatrix ℝ = fromBlocks 0 N Nᵀ 0 := by
  rw [adjMatrix_eq]; rfl

theorem adj_mulVec (v : Fin 46 ⊕ Fin 46 → ℝ) :
    G.adjMatrix ℝ *ᵥ v = Sum.elim (N *ᵥ (v ∘ Sum.inr)) (Nᵀ *ᵥ (v ∘ Sum.inl)) := by
  rw [adjMatrix_real, fromBlocks_mulVec]; simp

/-! ## Spectrum -/

theorem hasEigenvalue_iff (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (G.adjMatrix ℝ)) μ ↔
      ∃ v : Fin 46 ⊕ Fin 46 → ℝ, v ≠ 0 ∧ G.adjMatrix ℝ *ᵥ v = μ • v := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.mp hv.1⟩
  · rintro ⟨v, hv0, hv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.toLin'_apply] using hv), hv0⟩

theorem eig_sub {μ : ℝ} {v : Fin 46 ⊕ Fin 46 → ℝ} (hv0 : v ≠ 0)
    (hv : G.adjMatrix ℝ *ᵥ v = μ • v) : μ = 20 ∨ μ = 3 ∨ μ = -3 ∨ μ = -20 := by
  set x := v ∘ Sum.inl with hx
  set y := v ∘ Sum.inr with hy
  rw [adj_mulVec] at hv
  have h1 : N *ᵥ y = μ • x := by
    ext i; have := congrFun hv (Sum.inl i); simpa [hx, hy] using this
  have h2 : Nᵀ *ᵥ x = μ • y := by
    ext j; have := congrFun hv (Sum.inr j); simpa [hx, hy] using this
  have h3 : (9 : ℝ) • x + (w ⬝ᵥ x) • w = (μ * μ) • x := by
    rw [← NNt_mulVec, h2, mulVec_smul, h1, smul_smul]
  have h4 : (9 : ℝ) • y + (w' ⬝ᵥ y) • w' = (μ * μ) • y := by
    rw [← NtN_mulVec, h1, mulVec_smul, h2, smul_smul]
  have h5 : (w ⬝ᵥ x) * (400 - μ * μ) = 0 := by
    have := congrArg (fun z => w ⬝ᵥ z) h3
    simp only [dotProduct_add, dotProduct_smul, w_dot_w, smul_eq_mul] at this
    linarith
  have h6 : (w' ⬝ᵥ y) * (400 - μ * μ) = 0 := by
    have := congrArg (fun z => w' ⬝ᵥ z) h4
    simp only [dotProduct_add, dotProduct_smul, w'_dot_w', smul_eq_mul] at this
    linarith
  by_cases hs : w ⬝ᵥ x = 0 ∧ w' ⬝ᵥ y = 0
  · obtain ⟨hs1, hs2⟩ := hs
    rw [hs1, zero_smul, add_zero] at h3
    rw [hs2, zero_smul, add_zero] at h4
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      apply hv0
      ext (a | a)
      · exact congrFun hc.1 a
      · exact congrFun hc.2 a
    have h9 : μ * μ = 9 := by
      rcases hxy with hx0 | hy0
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
        have := congrFun h3 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this hi
        exact (mul_right_cancel₀ hi this).symm
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
        have := congrFun h4 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this hi
        exact (mul_right_cancel₀ hi this).symm
    have : (μ - 3) * (μ + 3) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · right; left; linarith
    · right; right; left; linarith
  · have h400 : μ * μ = 400 := by
      rw [not_and_or] at hs
      rcases hs with hs | hs
      · have := (mul_eq_zero.mp h5).resolve_left hs; linarith
      · have := (mul_eq_zero.mp h6).resolve_left hs; linarith
    have : (μ - 20) * (μ + 20) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; right; right; linarith

theorem eig_20 (s : ℝ) (hs : s * s = 1) :
    G.adjMatrix ℝ *ᵥ Sum.elim w (s • w') = (20 * s) • Sum.elim w (s • w') := by
  rw [adj_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_smul, N_mulVec_w', Nt_mulVec_w]
  ext (a | a)
  · simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    linear_combination (-20 * w' a) * hs

noncomputable def x0 : Fin 46 → ℝ := Pi.single 3 1 - Pi.single 4 1

theorem w_dot_x0 : w ⬝ᵥ x0 = 0 := by
  simp [x0, dotProduct_sub, w, w34.1, w34.2]

theorem eig_3 (s : ℝ) (hs : s * s = 1) :
    G.adjMatrix ℝ *ᵥ Sum.elim ((3 : ℝ) • x0) (s • (Nᵀ *ᵥ x0)) =
      (3 * s) • Sum.elim ((3 : ℝ) • x0) (s • (Nᵀ *ᵥ x0)) := by
  rw [adj_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [mulVec_smul, NNt_mulVec, w_dot_x0, zero_smul, add_zero]
  ext (a | a)
  · simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    linear_combination (-3 * (Nᵀ *ᵥ x0) a) * hs

theorem spectrum_eq : spectrum ℝ (G.adjMatrix ℝ) = {20, 3, -3, -20} := by
  rw [← Matrix.spectrum_toLin']
  ext μ
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum, hasEigenvalue_iff]
  constructor
  · rintro ⟨v, hv0, hv⟩
    simpa using eig_sub hv0 hv
  · intro hμ
    have ne20 : ∀ s : ℝ, Sum.elim w (s • w') ≠ 0 := by
      intro s h
      have := congrFun h (Sum.inl 0)
      have h1 : wv 0 = 1 := by decide +kernel
      simp [w, h1] at this
    have ne3 : ∀ s : ℝ, Sum.elim ((3 : ℝ) • x0) (s • (Nᵀ *ᵥ x0)) ≠ 0 := by
      intro s h
      have := congrFun h (Sum.inl 3)
      simp [x0] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
    rcases hμ with rfl | rfl | rfl | rfl
    · exact ⟨_, ne20 1, by simpa using eig_20 1 (by norm_num)⟩
    · exact ⟨_, ne3 1, by simpa using eig_3 1 (by norm_num)⟩
    · exact ⟨_, ne3 (-1), by simpa using eig_3 (-1) (by norm_num)⟩
    · exact ⟨_, ne20 (-1), by simpa using eig_20 (-1) (by norm_num)⟩

/-! ## Degrees, connectivity, bipartiteness -/

theorem degree_eq (v : Fin 46 ⊕ Fin 46) :
    G.degree v = Sum.elim (fun i => ∑ j, nb i j) (fun j => ∑ i, nb i j) v := by
  have h := SimpleGraph.adjMatrix_mulVec_const_apply (G := G) (α := ℕ) (a := 1) (v := v)
  rw [adjMatrix_eq, fromBlocks_mulVec] at h
  rcases v with i | j <;> simpa [mulVec, dotProduct] using h.symm

theorem degrees : Set.range (fun v => G.degree v) = {10, 13, 18, 34, 45} := by
  ext d
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, rfl⟩
    rw [degree_eq]
    rcases v with i | j
    · have := rowdeg i
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      simp only [Sum.elim_inl]; omega
    · have := coldeg j
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      simp only [Sum.elim_inr]; omega
  · obtain ⟨r0, r3, r1⟩ := rowdeg_vals
    obtain ⟨c2, c45⟩ := coldeg_vals
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨Sum.inl 0, by rw [degree_eq]; simpa using r0⟩
    · exact ⟨Sum.inl 3, by rw [degree_eq]; simpa using r3⟩
    · exact ⟨Sum.inr 2, by rw [degree_eq]; simpa using c2⟩
    · exact ⟨Sum.inl 1, by rw [degree_eq]; simpa using r1⟩
    · exact ⟨Sum.inr 45, by rw [degree_eq]; simpa using c45⟩

theorem reach0 (v : Fin 46 ⊕ Fin 46) : G.Reachable v (Sum.inl 0) := by
  have hrow : ∀ i : Fin 46, G.Reachable (Sum.inl i) (Sum.inl 0) := by
    intro i
    obtain ⟨j, hij, h0j⟩ := meet0 i
    have a1 : G.Adj (Sum.inl i) (Sum.inr j) := hij
    have a2 : G.Adj (Sum.inr j) (Sum.inl 0) := h0j
    exact a1.reachable.trans a2.reachable
  rcases v with i | j
  · exact hrow i
  · obtain ⟨i, hij⟩ := colpos j
    have a : G.Adj (Sum.inr j) (Sum.inl i) := hij
    exact a.reachable.trans (hrow i)

theorem connected : G.Connected :=
  { preconnected := fun u v => (reach0 u).trans (reach0 v).symm
    nonempty := ⟨Sum.inl 0⟩ }

theorem bipartite : G.Colorable 2 :=
  ⟨SimpleGraph.Coloring.mk (fun v => if v.isLeft then (0 : Fin 2) else 1)
    (by rintro (a | a) (b | b) h <;> simp_all [G, adj])⟩

/-- **Answer to Problem 3.7 / 2.2 (yes):** a connected bipartite graph with exactly four
distinct adjacency eigenvalues and five distinct valencies. -/
theorem main :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.Colorable 2 ∧ (spectrum ℝ (H.adjMatrix ℝ)).ncard = 4 ∧
        4 < (Set.range (fun v => H.degree v)).ncard := by
  refine ⟨Fin 46 ⊕ Fin 46, inferInstance, inferInstance, G, inferInstance, connected, bipartite,
    ?_, ?_⟩
  · rw [spectrum_eq]
    rw [Set.ncard_insert_of_notMem (by norm_num), Set.ncard_insert_of_notMem (by norm_num),
      Set.ncard_insert_of_notMem (by norm_num), Set.ncard_singleton]
  · rw [degrees]
    rw [Set.ncard_insert_of_notMem (by norm_num), Set.ncard_insert_of_notMem (by norm_num),
      Set.ncard_insert_of_notMem (by norm_num), Set.ncard_insert_of_notMem (by norm_num),
      Set.ncard_singleton]
    norm_num

end US30055
