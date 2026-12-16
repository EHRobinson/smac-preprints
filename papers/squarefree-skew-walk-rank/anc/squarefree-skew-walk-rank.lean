import Mathlib

/-!
# Square-free last invariant factor forces maximal binary skew-walk rank

Source: https://arxiv.org/abs/2609.03428
Limeng Lin, Wei Wang, Wei Wang and Hao Zhang,
"A New Sufficient Condition for Oriented Graphs Determined by Their Generalized Skew Spectra"
(2026), Problem 1.
Credit: @EHRobinson

An oriented graph is obtained by orienting each edge of a finite simple graph. Its integer
skew-adjacency matrix S has entry 1 for an arc i → j, -1 for an arc j → i, and 0 otherwise.
Let e be the all-ones column vector and W = [e, S e, ..., S^(n-1) e]. The family F_n consists
of all controllable oriented graphs on n vertices: those for which det W is nonzero.
The Smith normal form of W has positive invariant factors d_1 | ... | d_n. An integer is
square-free if no prime square divides it. Problem 1 asserts that, for every member of F_n,
square-freeness of d_n implies that the rank of W over the field with two elements is ceil(n/2).

Theorem 3 proves a sufficient criterion for determination by the generalized skew spectrum,
assuming square-free d_n, this binary rank equality, and two conditions on invariant
polynomials over odd prime fields. Lemma 8 gives a polynomial annihilating e modulo 2
of degree ceil(n/2), hence the corresponding rank upper bound. The paper reports supporting
computational experiments without a range or sample count; its displayed Examples 1 and 2
have orders 10 and 7, respectively, and binary ranks 5 and 4.

Conventions: vertices are Fin (m+1), so n is positive and the last invariant factor exists.
The source does not explicitly bound n below; n=0 is excluded because d_n is then undefined.
There is no parity restriction, connectedness condition, or self-converseness assumption.
Matrices encode graphs directly, with entries in {0,1,-1}, skew symmetry and zero diagonal.
Column j (zero-based) of WalkMatrix is S^j times the all-ones vector, not a transpose power.
Deleting row i and column j uses Fin.succAbove, producing every m-by-m minor. MinorGCD is
the natural-number gcd of their absolute determinants. For nonsingular W this is positive
and equals d_1 ... d_m by the determinantal-divisor characterization of Smith normal form;
thus |det W| / MinorGCD W is exactly d_n, with exact natural-number division. For n=1 the
unique deleted minor is the empty matrix, whose determinant is 1, so d_1=1 for W=[1].
No truncated subtraction is used. The functions are total on singular matrices, but membership
in F_n excludes those from the assertion, so division by zero cannot affect the conjecture.
BinaryRank is Matrix.rank after entrywise reduction to ZMod 2. The natural quotient
(m+2)/2 is ceil((m+1)/2), for either parity. Squarefree is applied to the positive natural
last invariant factor, equivalently excluding divisibility by the square of any prime.
-/

namespace OMA.S_squarefree_skew_walk_rank

/-- A skew-adjacency matrix of an orientation of a finite simple graph. -/
def IsOriented {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, S i j = 0 ∨ S i j = 1 ∨ S i j = -1) ∧
  (∀ i j, S j i = -S i j) ∧ (∀ i, S i i = 0)

/-- Column j is S^j e, where e is the all-ones column vector. -/
def WalkMatrix {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => ∑ k : Fin n, (S ^ j.val) i k

/-- The paper's F_n: precisely the controllable oriented graphs. -/
def InFamily {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsOriented S ∧ (WalkMatrix S).det ≠ 0

/-- The minor obtained by deleting row i and column j. -/
def DeletedMinor {m : ℕ} (W : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (i j : Fin (m+1)) : Matrix (Fin m) (Fin m) ℤ :=
  W.submatrix i.succAbove j.succAbove

/-- Gcd of the absolute determinants of all minors of size n-1. -/
def MinorGCD {m : ℕ} (W : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) : ℕ :=
  Finset.univ.gcd fun ij : Fin (m+1) × Fin (m+1) =>
    (DeletedMinor W ij.1 ij.2).det.natAbs

/-- For nonsingular W, the last Smith invariant factor, via determinantal divisors. -/
def LastInvariantFactor {m : ℕ} (W : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) : ℕ :=
  W.det.natAbs / MinorGCD W

/-- Rank after reducing every integer entry modulo 2. -/
noncomputable def BinaryRank {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  Matrix.rank (W.map (Int.castRingHom (ZMod 2)))

open Matrix

/-- Every cofactor is divisible by the determinantal divisor used in the statement. -/
lemma minorGCD_dvd_adjugate {m : ℕ}
    (W : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) (i j : Fin (m+1)) :
    (MinorGCD W : ℤ) ∣ W.adjugate i j := by
  have h : MinorGCD W ∣ (DeletedMinor W j i).det.natAbs :=
    Finset.gcd_dvd (Finset.mem_univ (j, i))
  have h' : (MinorGCD W : ℤ) ∣ (DeletedMinor W j i).det := by
    exact Int.natCast_dvd.mpr h
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact dvd_mul_of_dvd_right h' _

lemma minorGCD_dvd_det {m : ℕ}
    (W : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) :
    (MinorGCD W : ℤ) ∣ W.det := by
  have h := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℤ => M 0 0)
    (Matrix.mul_adjugate W)
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at h
  rw [← h]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (minorGCD_dvd_adjugate W i 0) _

lemma minorGCD_pos {m : ℕ}
    (W : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) (hW : W.det ≠ 0) :
    0 < MinorGCD W := by
  have h := minorGCD_dvd_det W
  by_contra hn
  have hz : MinorGCD W = 0 := by omega
  simp [hz, hW] at h

lemma squarefree_not_four_dvd {d : ℕ} (hd : Squarefree d) : ¬ 4 ∣ d := by
  intro h
  have hu := hd 2 h
  norm_num at hu

/-- Divide the adjugate by the gcd of its entries to obtain an integral inverse
multiple whose scalar has absolute value equal to the last invariant factor. -/
lemma exists_inverse_multiple {m : ℕ}
    (W : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) (hW : W.det ≠ 0) :
    ∃ (t : ℤ) (N : Matrix (Fin (m+1)) (Fin (m+1)) ℤ),
      t.natAbs = LastInvariantFactor W ∧ t ≠ 0 ∧
      W * N = t • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) ∧
      N * W = t • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) := by
  let g : ℤ := MinorGCD W
  let t : ℤ := W.det / g
  let N : Matrix (Fin (m+1)) (Fin (m+1)) ℤ := fun i j => W.adjugate i j / g
  have hg : g ≠ 0 := by
    dsimp [g]
    exact_mod_cast (minorGCD_pos W hW).ne'
  have ht : g * t = W.det := Int.mul_ediv_cancel' (minorGCD_dvd_det W)
  have hN : g • N = W.adjugate := by
    ext i j
    exact Int.mul_ediv_cancel' (minorGCD_dvd_adjugate W i j)
  refine ⟨t, N, ?_, ?_, ?_, ?_⟩
  · dsimp [t, g, LastInvariantFactor]
    rw [Int.natAbs_ediv_of_dvd (minorGCD_dvd_det W), Int.natAbs_natCast]
  · intro hz
    apply hW
    rw [← ht, hz, mul_zero]
  · apply smul_right_injective (M := Matrix (Fin (m+1)) (Fin (m+1)) ℤ) hg
    change g • (W * N) = g • (t • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ))
    calc
      _ = W * (g • N) := (Matrix.mul_smul W g N).symm
      _ = W.det • 1 := by rw [hN, Matrix.mul_adjugate]
      _ = _ := by rw [smul_smul, ht]
  · apply smul_right_injective (M := Matrix (Fin (m+1)) (Fin (m+1)) ℤ) hg
    change g • (N * W) = g • (t • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ))
    calc
      _ = (g • N) * W := (Matrix.smul_mul g N W).symm
      _ = W.det • 1 := by rw [hN, Matrix.adjugate_mul]
      _ = _ := by rw [smul_smul, ht]

/-- A squarefree denominator admits an inverse multiple with scalar twice an odd integer. -/
lemma exists_odd_inverse_multiple {m : ℕ}
    (W : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) (hW : W.det ≠ 0)
    (hsq : Squarefree (LastInvariantFactor W)) :
    ∃ (q : ℤ) (N : Matrix (Fin (m+1)) (Fin (m+1)) ℤ),
      (q : ZMod 2) = 1 ∧
      W * N = (2*q) • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) ∧
      N * W = (2*q) • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) := by
  obtain ⟨t, N, habs, ht, hWN, hNW⟩ := exists_inverse_multiple W hW
  have hfour : ¬ (4 : ℤ) ∣ t := by
    intro h
    apply squarefree_not_four_dvd hsq
    rw [← habs]
    exact Int.natCast_dvd.mp h
  have cast_one (q : ℤ) (hq : q % 2 = 1) : (q : ZMod 2) = 1 := by
    have hn : (q : ZMod 2) ≠ 0 := by
      intro hz
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd q 2).mp hz
      rw [Int.dvd_iff_emod_eq_zero] at hh
      omega
    generalize he : (q : ZMod 2) = a at *
    fin_cases a
    · exact (hn rfl).elim
    · rfl
  by_cases he : t % 2 = 0
  · have htq : t = 2 * (t/2) := by omega
    refine ⟨t/2, N, cast_one _ ?_, ?_, ?_⟩
    · have : t % 4 ≠ 0 := by simpa only [Int.dvd_iff_emod_eq_zero] using hfour
      omega
    · simpa only [← htq] using hWN
    · simpa only [← htq] using hNW
  · refine ⟨t, (2 : ℤ) • N, cast_one _ (by omega), ?_, ?_⟩
    · rw [Matrix.mul_smul, hWN, smul_smul]
    · rw [Matrix.smul_mul, hNW, smul_smul]

/-- The elementary lift modulo four identifies the binary image of an inverse
multiple with the binary kernel of the original matrix. -/
lemma binary_range_eq_ker {n : ℕ} (W N : Matrix (Fin n) (Fin n) ℤ) (q : ℤ)
    (hq : (q : ZMod 2) = 1)
    (hWN : W * N = (2*q) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hNW : N * W = (2*q) • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    LinearMap.range (N.map (Int.castRingHom (ZMod 2))).mulVecLin =
      LinearMap.ker (W.map (Int.castRingHom (ZMod 2))).mulVecLin := by
  classical
  let cast := Int.castRingHom (ZMod 2)
  have hzprod : W.map cast * N.map cast = 0 := by
    rw [← Matrix.map_mul]
    ext i j
    rw [hWN]
    change cast (((2*q) • (1 : Matrix (Fin n) (Fin n) ℤ)) i j) = 0
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
    have htwo : cast 2 = 0 := by decide
    rw [htwo, zero_mul, zero_mul]
  apply le_antisymm
  · rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, hzprod, Matrix.mulVecLin_zero]
  · intro x hx
    change (W.map cast).mulVec x = 0 at hx
    let z : Fin n → ℤ := fun i => (x i).val
    have hz : cast ∘ z = x := by
      ext i
      exact ZMod.natCast_zmod_val (x i)
    have hdiv (i : Fin n) : (2 : ℤ) ∣ (W.mulVec z) i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      change cast ((W.mulVec z) i) = 0
      rw [RingHom.map_mulVec, hz]
      exact congrFun hx i
    let y : Fin n → ℤ := fun i => (W.mulVec z) i / 2
    have hy : W.mulVec z = (2 : ℤ) • y := by
      ext i
      exact (Int.mul_ediv_cancel' (hdiv i)).symm
    have hNy : N.mulVec y = q • z := by
      apply smul_right_injective (M := Fin n → ℤ) (by norm_num : (2 : ℤ) ≠ 0)
      calc
        (2 : ℤ) • N.mulVec y = N.mulVec ((2 : ℤ) • y) := by rw [Matrix.mulVec_smul]
        _ = N.mulVec (W.mulVec z) := by rw [hy]
        _ = (N * W).mulVec z := Matrix.mulVec_mulVec _ _ _
        _ = (2 : ℤ) • (q • z) := by rw [hNW, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    refine ⟨cast ∘ y, ?_⟩
    change (N.map cast).mulVec (cast ∘ y) = x
    ext i
    rw [← RingHom.map_mulVec, hNy]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    change (q : ZMod 2) * cast (z i) = x i
    rw [hq, one_mul]
    exact congrFun hz i

/-- In characteristic two, the norm for the dot product is the coordinate sum. -/
lemma binary_dot_self {n : ℕ} (x : Fin n → ZMod 2) :
    dotProduct x x = dotProduct (fun _ => 1) x := by
  apply Finset.sum_congr rfl
  intro i _
  generalize x i = a
  fin_cases a <;> rfl

/-- A symmetric binary matrix with zero diagonal defines an alternating form. -/
lemma binary_dot_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (hs : A.IsSymm) (hd : ∀ i, A i i = 0) (x : Fin n → ZMod 2) :
    dotProduct x (A.mulVec x) = 0 := by
  classical
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [← Finset.sum_product']
  apply Finset.sum_ninvolution Prod.swap
  · intro ij
    have hsym : A ij.2 ij.1 = A ij.1 ij.2 := congrFun (congrFun hs ij.1) ij.2
    simp only [Prod.swap, hsym]
    ring_nf
    have htwo : (2 : ZMod 2) = 0 := by decide
    rw [htwo, mul_zero]
  · rintro ⟨i, j⟩ hne heq
    have hij : j = i := congrArg Prod.fst heq
    subst j
    simp [hd] at hne
  · intro ij; simp
  · intro ij; exact Prod.swap_swap ij

lemma binary_oriented_symmetric {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ)
    (hS : IsOriented S) : (S.map (Int.castRingHom (ZMod 2))).IsSymm := by
  ext i j
  change (S j i : ZMod 2) = (S i j : ZMod 2)
  rw [hS.2.1 i j, Int.cast_neg]
  exact ZMod.neg_eq_self_mod_two _

lemma binary_oriented_diag {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ)
    (hS : IsOriented S) : ∀ i, S.map (Int.castRingHom (ZMod 2)) i i = 0 := by
  intro i
  change (S i i : ZMod 2) = 0
  simp [hS.2.2 i]

/-- Move all powers to the second argument of a symmetric dot-product pairing. -/
lemma binary_orbit_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (hs : A.IsSymm) (x y : Fin n → ZMod 2) (i j : ℕ) :
    dotProduct ((A ^ i).mulVec x) ((A ^ j).mulVec y) =
      dotProduct x ((A ^ (i+j)).mulVec y) := by
  calc
    _ = dotProduct x ((A ^ i).mulVec ((A ^ j).mulVec y)) := by
      rw [Matrix.dotProduct_mulVec x, ← Matrix.mulVec_transpose, hs.pow i]
    _ = _ := by rw [Matrix.mulVec_mulVec, pow_add]

/-- Every positive moment of the all-ones binary orbit vanishes. -/
lemma binary_moment_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (hs : A.IsSymm) (hd : ∀ i, A i i = 0) (k : ℕ) (hk : 0 < k) :
    dotProduct (fun _ => 1) ((A ^ k).mulVec (fun _ => 1)) = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let e : Fin n → ZMod 2 := fun _ => 1
    have heven : dotProduct e ((A ^ (k/2 + k/2)).mulVec e) =
        dotProduct e ((A ^ (k/2)).mulVec e) := by
      rw [← binary_orbit_pair A hs e e, binary_dot_self]
    have hodd : dotProduct e ((A ^ (k/2 + (k/2+1))).mulVec e) = 0 := by
      rw [← binary_orbit_pair A hs e e, pow_succ', ← Matrix.mulVec_mulVec]
      exact binary_dot_mul_self A hs hd _
    by_cases hmod : k % 2 = 0
    · have heq : k = k/2 + k/2 := by omega
      change dotProduct e ((A ^ k).mulVec e) = 0
      rw [heq, heven]
      exact ih (k/2) (by omega) (by omega)
    · have heq : k = k/2 + (k/2+1) := by omega
      simpa only [← heq] using hodd

/-- Reduction commutes with the construction of each walk column. -/
lemma binary_walk_col {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    ((WalkMatrix S).map (Int.castRingHom (ZMod 2))).col j =
      ((S.map (Int.castRingHom (ZMod 2))) ^ j.val).mulVec (fun _ => 1) := by
  ext i
  simp only [Matrix.col_apply, Matrix.map_apply, WalkMatrix, map_sum,
    ← Matrix.map_pow, Matrix.mulVec, dotProduct, mul_one]

lemma binary_rank_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The upper bound does not need controllability or the squarefree hypothesis. -/
lemma binaryRank_walk_le {m : ℕ} (S : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (hS : IsOriented S) : BinaryRank (WalkMatrix S) ≤ (m+2)/2 := by
  classical
  let A := S.map (Int.castRingHom (ZMod 2))
  let W := (WalkMatrix S).map (Int.castRingHom (ZMod 2))
  let T : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod 2) :=
    fun i j => if j = 0 then 0 else W i j
  let E : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod 2) :=
    Matrix.vecMulVec (fun _ => 1) (Pi.single 0 1)
  have hsym : A.IsSymm := binary_oriented_symmetric S hS
  have hdiag : ∀ i, A i i = 0 := binary_oriented_diag S hS
  have hcol (j : Fin (m+1)) : W.col j = (A ^ j.val).mulVec (fun _ => 1) :=
    binary_walk_col S j
  have hdecomp : W = T + E := by
    ext i j
    change W i j = (if j = 0 then 0 else W i j) +
      1 * (Pi.single 0 1 : Fin (m+1) → ZMod 2) j
    by_cases hj : j = 0
    · subst j
      have h := congrFun (hcol 0) i
      simpa using h
    · simp [hj, Pi.single_apply]
  have hr : W.rank ≤ T.rank + 1 := by
    rw [hdecomp]
    exact (binary_rank_add_le T E).trans
      (Nat.add_le_add_left (Matrix.rank_vecMulVec_le _ _) _)
  have hzero : W.transpose * T = 0 := by
    ext i j
    change dotProduct (W.col i) (T.col j) = 0
    by_cases hj : j = 0
    · subst j
      change dotProduct (W.col i) (fun _ => 0) = 0
      simp [dotProduct]
    · have ht : T.col j = W.col j := by
        ext k
        change (if j = 0 then 0 else W k j) = W k j
        rw [if_neg hj]
      rw [ht, hcol i, hcol j, binary_orbit_pair A hsym]
      apply binary_moment_zero A hsym hdiag
      have : 0 < j.val := by
        have : j.val ≠ 0 := fun hz => hj (Fin.ext hz)
        omega
      omega
  have hdim := Matrix.rank_add_rank_le_card_of_mul_eq_zero hzero
  rw [Matrix.rank_transpose, Fintype.card_fin] at hdim
  change W.rank ≤ (m+2)/2
  omega

/-- A binary cyclic orbit inside the even-coordinate-sum hyperplane is isotropic. -/
lemma binary_cyclic_gram_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (hs : A.IsSymm) (hd : ∀ i, A i i = 0) (v : Fin n → ZMod 2)
    (hv : ∀ k, k < n → dotProduct (fun _ => 1) ((A ^ k).mulVec v) = 0) :
    let V : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => ((A ^ j.val).mulVec v) i
    V.transpose * V = 0 := by
  intro V
  ext i j
  change dotProduct ((A ^ i.val).mulVec v) ((A ^ j.val).mulVec v) = 0
  rw [binary_orbit_pair A hs]
  let k := (i.val+j.val)/2
  by_cases hp : (i.val+j.val) % 2 = 0
  · have heq : i.val+j.val = k+k := by dsimp [k]; omega
    rw [heq, ← binary_orbit_pair A hs, binary_dot_self]
    apply hv
    dsimp [k]
    have := i.isLt
    have := j.isLt
    omega
  · have heq : i.val+j.val = k+(k+1) := by dsimp [k]; omega
    rw [heq, ← binary_orbit_pair A hs, pow_succ', ← Matrix.mulVec_mulVec]
    exact binary_dot_mul_self A hs hd _

lemma binary_cyclic_rank_le {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (hs : A.IsSymm) (hd : ∀ i, A i i = 0) (v : Fin n → ZMod 2)
    (hv : ∀ k, k < n → dotProduct (fun _ => 1) ((A ^ k).mulVec v) = 0) :
    2 * (Matrix.rank (fun i j : Fin n => ((A ^ j.val).mulVec v) i)) ≤ n := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero
    (binary_cyclic_gram_zero A hs hd v hv)
  let V : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => ((A ^ j.val).mulVec v) i
  change V.transpose.rank + V.rank ≤ Fintype.card (Fin n) at h
  change 2 * V.rank ≤ n
  rw [Matrix.rank_transpose, Fintype.card_fin] at h
  omega

/-- Cayley--Hamilton written with integral (or arbitrary ring) coefficients. -/
lemma pow_card_as_sum {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A ^ n = ∑ j : Fin n, (-A.charpoly.coeff j.val) • A ^ j.val := by
  have h := A.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin, Finset.sum_range_succ] at h
  have hc : A.charpoly.coeff n = 1 := by
    simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
      A.charpoly_monic.coeff_natDegree
  rw [hc, one_smul] at h
  apply eq_neg_of_add_eq_zero_right at h
  rw [h]
  simp only [neg_smul, Finset.sum_neg_distrib]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun k => A.charpoly.coeff k • A ^ k) n).symm

/-- The first n orbit vectors already span an invariant submodule. -/
lemma orbit_span_invariant {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    ∀ x ∈ Submodule.span R (Set.range (fun j : Fin n => (A ^ j.val).mulVec v)),
      A.mulVec x ∈ Submodule.span R (Set.range (fun j : Fin n => (A ^ j.val).mulVec v)) := by
  let H := Submodule.span R (Set.range (fun j : Fin n => (A ^ j.val).mulVec v))
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    by_cases hj : j.val + 1 < n
    · exact Submodule.subset_span ⟨⟨j.val+1, hj⟩, rfl⟩
    · have heq : j.val+1 = n := by have := j.isLt; omega
      rw [heq, pow_card_as_sum, Matrix.sum_mulVec]
      apply Submodule.sum_mem
      intro k _
      rw [Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  | zero => simpa only [Matrix.mulVec_zero] using (Submodule.zero_mem H)
  | add x y hx hy ihx ihy => simpa only [Matrix.mulVec_add] using H.add_mem ihx ihy
  | smul a x hx ih => simpa only [Matrix.mulVec_smul] using H.smul_mem a ih

/-- The transpose walk basis conjugates the transpose operator to an integral
companion matrix. The second assertion records the companion column recurrence. -/
lemma walk_companion {m : ℕ} (S : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) :
    ∃ (C : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
      (c : Fin (m+1) → ℤ),
      (WalkMatrix S).transpose * S.transpose = C * (WalkMatrix S).transpose ∧
      ∀ (N : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) (j : Fin m),
        (N * C).col j.succ = N.col j.castSucc + c j.succ • N.col (Fin.last m) := by
  classical
  let c : Fin (m+1) → ℤ := fun j => -S.charpoly.coeff j.val
  let C : Matrix (Fin (m+1)) (Fin (m+1)) ℤ :=
    Fin.lastCases c (fun i j => if j = i.succ then 1 else 0)
  have hrow (i : Fin (m+1)) :
      ((WalkMatrix S).transpose * S.transpose).row i =
        (S ^ (i.val+1)).mulVec (fun _ => 1) := by
    ext j
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.row_apply, Matrix.mul_apply, Matrix.transpose_apply,
      WalkMatrix, Matrix.mulVec, dotProduct, mul_one]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  refine ⟨C, c, ?_, ?_⟩
  · ext i j
    change (((WalkMatrix S).transpose * S.transpose).row i) j = _
    rw [hrow]
    rw [Matrix.mul_apply]
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.val_last]
      rw [pow_card_as_sum, Matrix.sum_mulVec]
      simp only [Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply]
      simp [C, c, Matrix.transpose_apply, WalkMatrix,
        Matrix.mulVec, dotProduct]
    | cast i =>
      simp [C, Matrix.transpose_apply, WalkMatrix,
        Matrix.mulVec, dotProduct]
  · intro N j
    ext i
    simp only [Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_castSucc,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp [C, mul_ite, Fin.succ_inj, mul_comm]

lemma int_matrix_left_cancel {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ)
    (hW : W.det ≠ 0) {A B : Matrix (Fin n) (Fin n) ℤ} (h : W * A = W * B) : A = B := by
  ext i j
  have hv : W.mulVec (A.col j) = W.mulVec (B.col j) := by
    ext k
    exact congrFun (congrFun h k) j
  exact congrFun (Matrix.mulVec_injective_of_det_ne_zero hW hv) i

/-- A companion recurrence makes the image cyclic, generated by the last column. -/
lemma cyclic_range_of_recurrence {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ}
    (A N C : Matrix (Fin (m+1)) (Fin (m+1)) R) (c : Fin (m+1) → R)
    (hcomm : A * N = N * C)
    (hrec : ∀ j : Fin m, A.mulVec (N.col j.succ) =
      N.col j.castSucc + c j.succ • N.col (Fin.last m)) :
    LinearMap.range N.mulVecLin =
      LinearMap.range (Matrix.mulVecLin
        (fun i j : Fin (m+1) => ((A ^ j.val).mulVec (N.col (Fin.last m))) i)) := by
  classical
  let v := N.col (Fin.last m)
  let H := Submodule.span R (Set.range (fun j : Fin (m+1) => (A ^ j.val).mulVec v))
  have hv : v ∈ H := by
    exact Submodule.subset_span ⟨0, by simp⟩
  have hncol (j : Fin (m+1)) : N.col j ∈ LinearMap.range N.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hstable (x : Fin (m+1) → R) (hx : x ∈ LinearMap.range N.mulVecLin) :
      A.mulVec x ∈ LinearMap.range N.mulVecLin := by
    obtain ⟨y, rfl⟩ := hx
    refine ⟨C.mulVec y, ?_⟩
    change N.mulVec (C.mulVec y) = A.mulVec (N.mulVec y)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm]
  have hpow (k : ℕ) : (A ^ k).mulVec v ∈ LinearMap.range N.mulVecLin := by
    induction k with
    | zero => simpa using hncol (Fin.last m)
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hstable _ ih
  have hcols (j : Fin (m+1)) : N.col j ∈ H := by
    induction j using Fin.reverseInduction with
    | last => exact hv
    | cast j ih =>
      have heq : N.col j.castSucc = A.mulVec (N.col j.succ) - c j.succ • v :=
        eq_sub_of_add_eq (hrec j).symm
      rw [heq]
      exact H.sub_mem (orbit_span_invariant A v _ ih) (H.smul_mem _ hv)
  let V : Matrix (Fin (m+1)) (Fin (m+1)) R :=
    fun i j => ((A ^ j.val).mulVec v) i
  change LinearMap.range N.mulVecLin = LinearMap.range V.mulVecLin
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hcols j
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change (A ^ j.val).mulVec v ∈ Submodule.span R (Set.range N.col)
    rw [← Matrix.range_mulVecLin]
    exact hpow j.val

/-- The integral inverse transpose has cyclic binary image. -/
lemma inverse_transpose_cyclic {m : ℕ}
    (S N : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) (t : ℤ)
    (hW : (WalkMatrix S).det ≠ 0)
    (hNW : N * WalkMatrix S = t • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)) :
    let A := S.transpose.map (Int.castRingHom (ZMod 2))
    let B := N.transpose.map (Int.castRingHom (ZMod 2))
    LinearMap.range B.mulVecLin =
      LinearMap.range (Matrix.mulVecLin
        (fun i j : Fin (m+1) => ((A ^ j.val).mulVec (B.col (Fin.last m))) i)) := by
  classical
  intro A B
  obtain ⟨C, c, hC, hrec⟩ := walk_companion S
  have hWN : (WalkMatrix S).transpose * N.transpose =
      t • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one] using
      congrArg Matrix.transpose hNW
  have hcomm : S.transpose * N.transpose = N.transpose * C := by
    apply int_matrix_left_cancel (WalkMatrix S).transpose (by simpa using hW)
    calc
      _ = C * ((WalkMatrix S).transpose * N.transpose) := by
        rw [← Matrix.mul_assoc, hC, Matrix.mul_assoc]
      _ = C * (t • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)) := by rw [hWN]
      _ = (t • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)) * C := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      _ = _ := by rw [← Matrix.mul_assoc, hWN]
  have hbcomm : A * B = B * C.map (Int.castRingHom (ZMod 2)) := by
    simpa only [Matrix.map_mul] using
      congrArg (fun M => M.map (Int.castRingHom (ZMod 2))) hcomm
  apply cyclic_range_of_recurrence A B (C.map (Int.castRingHom (ZMod 2)))
    (fun j => (c j : ZMod 2)) hbcomm
  intro j
  have hh := hrec N.transpose j
  rw [← hcomm] at hh
  ext i
  have he := congrArg (fun x : Fin (m+1) → ℤ => (x i : ZMod 2)) hh
  simpa only [A, B, Int.coe_castRingHom, Matrix.col_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.mulVec, dotProduct, map_sum, Int.cast_sum, Int.cast_mul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add] using he

/-- Problem 1: square-free last invariant factor implies rank₂ W = ceil(n/2). -/
theorem main : ∀ (m : ℕ) (S : Matrix (Fin (m+1)) (Fin (m+1)) ℤ),
    InFamily S → Squarefree (LastInvariantFactor (WalkMatrix S)) →
      BinaryRank (WalkMatrix S) = (m+2)/2 := by
  intro m S hS hsq
  classical
  obtain ⟨q, N, hq, hWN, hNW⟩ := exists_odd_inverse_multiple (WalkMatrix S) hS.2 hsq
  let cast := Int.castRingHom (ZMod 2)
  let A := S.transpose.map cast
  let B := N.transpose.map cast
  let W := (WalkMatrix S).transpose.map cast
  let V : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod 2) :=
    fun i j => ((A ^ j.val).mulVec (B.col (Fin.last m))) i
  have hker : LinearMap.range B.mulVecLin = LinearMap.ker W.mulVecLin := by
    apply binary_range_eq_ker (WalkMatrix S).transpose N.transpose q hq
    · simpa only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one] using
        congrArg Matrix.transpose hNW
    · simpa only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one] using
        congrArg Matrix.transpose hWN
  have hcyc : LinearMap.range B.mulVecLin = LinearMap.range V.mulVecLin :=
    inverse_transpose_cyclic S N (2*q) hS.2 hNW
  have hA : A = S.map cast := by
    dsimp [A]
    rw [Matrix.transpose_map]
    exact binary_oriented_symmetric S hS.1
  have hs : A.IsSymm := by rw [hA]; exact binary_oriented_symmetric S hS.1
  have hd : ∀ i, A i i = 0 := by rw [hA]; exact binary_oriented_diag S hS.1
  have hv (k : ℕ) (hk : k < m+1) :
      dotProduct (fun _ => 1) ((A ^ k).mulVec (B.col (Fin.last m))) = 0 := by
    have hx : V.col ⟨k, hk⟩ ∈ LinearMap.ker W.mulVecLin := by
      rw [← hker, hcyc, Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    change W.mulVec (V.col ⟨k, hk⟩) = 0 at hx
    have he := congrFun hx 0
    change dotProduct (((WalkMatrix S).map cast).col 0) (V.col ⟨k, hk⟩) = 0 at he
    rw [binary_walk_col S 0] at he
    have hcol : V.col ⟨k, hk⟩ = (A ^ k).mulVec (B.col (Fin.last m)) := by
      ext i
      rfl
    rw [hcol] at he
    simpa only [Fin.val_zero, pow_zero, Matrix.one_mulVec] using he
  have hsmall : 2 * V.rank ≤ m+1 := binary_cyclic_rank_le A hs hd _ hv
  have hn : W.rank + V.rank = m+1 := by
    have h := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
    rw [← hker, hcyc] at h
    simpa only [Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h
  have hrank : W.rank = BinaryRank (WalkMatrix S) := by
    dsimp [W, BinaryRank, cast]
    rw [Matrix.transpose_map, Matrix.rank_transpose]
  rw [hrank] at hn
  have hu := binaryRank_walk_le S hS.1
  omega

end OMA.S_squarefree_skew_walk_rank

#print axioms OMA.S_squarefree_skew_walk_rank.main
