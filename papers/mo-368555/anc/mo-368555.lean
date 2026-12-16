import OMAStatements.S_mo_368555

namespace OMA.S_mo_368555.Ex

open OMA.S_mo_368555 Finset

/-! ## The example: the surface with eight rays, times the projective line -/

def V : Fin 10 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![0, 1, 0], ![-1, 0, 0], ![-1, -1, 0], ![-1, -2, 0],
    ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- Ray `i` lies in maximal cone `a`: cone `a` has the surface rays `a % 8`, `a % 8 + 1`
(mod 8) and the vertical ray `8 + a / 8`. -/
def inCone (a i : ℕ) : Bool := i == a % 8 || i == (a % 8 + 1) % 8 || i == 8 + a / 8

def coneF (a : Fin 16) : Finset (Fin 10) := univ.filter fun i => inCone a.val i.val = true

def C : Finset (Finset (Fin 10)) := univ.image coneF

def idot (m x : Fin 3 → ℤ) : ℤ := m 0 * x 0 + m 1 * x 1 + m 2 * x 2

def tab3 (L : List (List ℤ)) (n : ℕ) : Fin 3 → ℤ := fun k => (L.getD n []).getD k.val 0

def sepT : List (List ℤ) := [[0, 0], [1, -1], [3, -2], [2, -1], [1, 0], [1, 0], [1, 1], [0, 1], [-3, 3], [0, 0], [2, -1], [3, -1], [1, 0], [-2, 3], [-2, 3], [-2, 3], [-3, 2], [-2, 1], [0, 0], [1, 0], [1, 1], [-2, 3], [-3, 2], [-3, 2], [-3, 1], [-3, 1], [-3, 0], [0, 0], [0, 1], [-2, 3], [-3, 2], [-3, 1], [-3, -3], [-3, -3], [-3, -3], [0, -3], [0, 0], [-3, 3], [-3, 2], [-3, 1], [-3, -3], [-3, -3], [-3, -3], [1, -3], [1, -1], [0, 0], [-2, 1], [-3, 1], [-3, -3], [-3, -3], [-3, -3], [1, -3], [3, -2], [2, -1], [0, 0], [-3, 0], [0, -3], [1, -3], [1, -3], [1, -3], [2, -1], [3, -1], [1, 0], [0, 0]]
def mT : List (List ℤ) := [[-1, 0, -1], [0, -1, -1], [2, -2, -1], [3, -2, -1], [3, -1, -1], [2, 0, -1], [0, 1, -1], [-1, 1, -1], [-1, 0, 1], [0, -1, 1], [2, -2, 1], [3, -2, 1], [3, -1, 1], [2, 0, 1], [0, 1, 1], [-1, 1, 1]]
def muT : List (List ℤ) := [[1, 0, 1], [1, 0, 1], [-1, 1, 1], [-1, 1, 1], [-1, 0, 1], [-1, 0, 1], [1, -1, 1], [1, -1, 1], [1, 0, -1], [1, 0, -1], [-1, 1, -1], [-1, 1, -1], [-1, 0, -1], [-1, 0, -1], [1, -1, -1], [1, -1, -1]]
def nuT : List (List ℤ) := [[0, 1, 0], [2, -1, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 1, 0], [2, -1, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]]
def invT : List (List (List ℤ)) := [[[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0]], [[0, 2, -1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0]], [[0, 0, 1, -2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0]], [[0, 0, 0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0]], [[0, 0, 0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0]], [[0, 0, 0, 0, 0, -2, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0]], [[0, 0, 0, 0, 0, 0, -1, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0]], [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0]], [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1]], [[0, 2, -1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1]], [[0, 0, 1, -2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1]], [[0, 0, 0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1]], [[0, 0, 0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1]], [[0, 0, 0, 0, 0, -2, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1]], [[0, 0, 0, 0, 0, 0, -1, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1]], [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1]]]

/-- Separating functional for the cone pair `(a, b)`. -/
def sepF (a b : ℕ) : Fin 3 → ℤ := fun k =>
  if k.val = 2 then (if a / 8 = b / 8 then 0 else if a / 8 = 0 then 1 else -1)
  else if a % 8 = b % 8 then 0 else tab3 sepT ((a % 8) * 8 + b % 8) k

def invF (a k : ℕ) (i : ℕ) : ℤ := ((invT.getD a []).getD k []).getD i 0

def lin10 (f : Fin 10 → ℤ) (c : Fin 3) : ℤ := ∑ i, f i * V i c

/-! ## Certificates, checked by the kernel -/

theorem meet_table : ∀ a b : Fin 16, ∀ i : Fin 10,
    (inCone a.val i.val = true → inCone b.val i.val = false → 0 < idot (sepF a.val b.val) (V i)) ∧
    (inCone a.val i.val = true → inCone b.val i.val = true → idot (sepF a.val b.val) (V i) = 0) ∧
    (inCone b.val i.val = true → inCone a.val i.val = false → idot (sepF a.val b.val) (V i) < 0) := by
  decide +kernel

theorem proj_table : ∀ a : Fin 16, ∀ i : Fin 10,
    (inCone a.val i.val = true → idot (tab3 mT a.val) (V i) = -(![1, 1, 2, 2, 3, 2, 2, 1, 1, 1] i : ℤ)) ∧
    (inCone a.val i.val = false → -(![1, 1, 2, 2, 3, 2, 2, 1, 1, 1] i : ℤ) < idot (tab3 mT a.val) (V i)) := by
  decide +kernel

theorem gauge_table : ∀ a : Fin 16, ∀ i : Fin 10,
    (inCone a.val i.val = true → idot (tab3 muT a.val) (V i) = 1) ∧
    idot (tab3 muT a.val) (V i) ≤ 1 ∧
    (inCone a.val i.val = true → idot (tab3 nuT a.val) (V i) = if i.val = 1 then 1 else 0) ∧
    (idot (tab3 muT a.val) (V i) = 1 →
      ((if i.val = 1 then 1 else 0) - idot (tab3 nuT a.val) (V i)) % 2 = 0) := by
  decide +kernel

theorem inv_table : ∀ a : Fin 16, ∀ k : Fin 3,
    (∀ i : Fin 10, inCone a.val i.val = false → invF a.val k.val i.val = 0) ∧
    ∀ c : Fin 3, lin10 (fun i => invF a.val k.val i.val) c = if c = k then 1 else 0 := by
  decide +kernel

theorem card_table : ∀ a : Fin 16, (coneF a).card = 3 := by decide +kernel

theorem ray_table : ∀ i : Fin 10, ∃ a : Fin 16, inCone a.val i.val = true := by decide +kernel

theorem inj_table : ∀ i j : Fin 10, V i = V j → i = j := by decide +kernel

/-! ## Generic lemmas -/

theorem mem_coneF {a : Fin 16} {i : Fin 10} : i ∈ coneF a ↔ inCone a.val i.val = true := by
  simp [coneF]

theorem not_mem_coneF {a : Fin 16} {i : Fin 10} : i ∉ coneF a ↔ inCone a.val i.val = false := by
  simp [coneF]

theorem mem_C {σ : Finset (Fin 10)} : σ ∈ C ↔ ∃ a, coneF a = σ := by
  simp [C]

theorem dot_sum {ι : Type} [Fintype ι] (ℓ : Fin 3 → ℝ) (c : ι → ℝ) (w : ι → Fin 3 → ℝ) :
    dot ℓ (∑ i, c i • w i) = ∑ i, c i * dot ℓ (w i) := by
  unfold dot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem dot_finsum {ι : Type} (s : Finset ι) (ℓ : Fin 3 → ℝ) (w : ι → Fin 3 → ℝ) :
    dot ℓ (∑ i ∈ s, w i) = ∑ i ∈ s, dot ℓ (w i) := by
  unfold dot
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem dot_cast (m : Fin 3 → ℤ) (i : Fin 10) :
    dot (fun k => (m k : ℝ)) (vecR V i) = (idot m (V i) : ℝ) := by
  simp [dot, idot, vecR, Fin.sum_univ_three]

theorem meet_of_sep {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Fin 3 → ℤ)
    (σ τ : Finset ι) (ℓ : Fin 3 → ℝ)
    (h1 : ∀ i ∈ σ, i ∉ τ → 0 < dot ℓ (vecR v i))
    (h2 : ∀ i ∈ σ, i ∈ τ → dot ℓ (vecR v i) = 0)
    (h3 : ∀ j ∈ τ, j ∉ σ → dot ℓ (vecR v j) < 0) :
    coneR v σ ∩ coneR v τ = coneR v (σ ∩ τ) := by
  ext x
  constructor
  · rintro ⟨⟨c, hc0, hcs, rfl⟩, ⟨d, hd0, hds, hx⟩⟩
    have hterm : ∀ i, 0 ≤ c i * dot ℓ (vecR v i) := by
      intro i
      by_cases hi : i ∈ σ
      · by_cases hit : i ∈ τ
        · rw [h2 i hi hit, mul_zero]
        · exact mul_nonneg (hc0 i) (h1 i hi hit).le
      · rw [hcs i hi, zero_mul]
    have hterm' : ∀ j, d j * dot ℓ (vecR v j) ≤ 0 := by
      intro j
      by_cases hj : j ∈ τ
      · by_cases hjs : j ∈ σ
        · rw [h2 j hjs hj, mul_zero]
        · exact mul_nonpos_of_nonneg_of_nonpos (hd0 j) (h3 j hj hjs).le
      · rw [hds j hj, zero_mul]
    have hle : dot ℓ (∑ i, c i • vecR v i) ≤ 0 := by
      rw [hx, dot_sum]; exact Finset.sum_nonpos fun j _ => hterm' j
    rw [dot_sum] at hle
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).mp
      (le_antisymm hle (Finset.sum_nonneg fun i _ => hterm i))
    refine ⟨c, hc0, fun i hi => ?_, rfl⟩
    by_cases his : i ∈ σ
    · have hit : i ∉ τ := fun h => hi (Finset.mem_inter.mpr ⟨his, h⟩)
      have := hzero i (Finset.mem_univ _)
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (h1 i his hit).ne'
    · exact hcs i his
  · rintro ⟨c, hc0, hcs, rfl⟩
    refine ⟨⟨c, hc0, fun i hi => hcs i fun h => hi (Finset.mem_inter.mp h).1, rfl⟩,
      ⟨c, hc0, fun i hi => hcs i fun h => hi (Finset.mem_inter.mp h).2, rfl⟩⟩

/-! ## The fan hypotheses -/

theorem sum_eval (c : Fin 10 → ℝ) : ∑ i, c i • vecR V i =
    ![c 0 + c 1 + c 2 - c 4 - c 5 - c 6, c 1 + 2 * c 2 + c 3 - c 5 - 2 * c 6 - c 7, c 8 - c 9] := by
  funext k
  fin_cases k <;> simp [Fin.sum_univ_succ, vecR, V] <;> ring

theorem memC_three (x : Fin 3 → ℝ) (a : Fin 16) (i j l : Fin 10) (α β γ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hi : inCone a.val i.val = true)
    (hj : inCone a.val j.val = true) (hl : inCone a.val l.val = true)
    (hx : x = α • vecR V i + β • vecR V j + γ • vecR V l) : ∃ σ ∈ C, x ∈ coneR V σ := by
  refine ⟨coneF a, mem_C.mpr ⟨a, rfl⟩,
    fun t => (if t = i then α else 0) + (if t = j then β else 0) + (if t = l then γ else 0),
    fun t => ?_, fun t ht => ?_, ?_⟩
  · have h1 : 0 ≤ (if t = i then α else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ (if t = j then β else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if t = l then γ else 0) := by split_ifs <;> linarith
    linarith
  · have hti : t ≠ i := by rintro rfl; exact ht (mem_coneF.mpr hi)
    have htj : t ≠ j := by rintro rfl; exact ht (mem_coneF.mpr hj)
    have htl : t ≠ l := by rintro rfl; exact ht (mem_coneF.mpr hl)
    simp [hti, htj, htl]
  · rw [hx]
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

theorem complete_ex (x : Fin 3 → ℝ) : ∃ σ ∈ C, x ∈ coneR V σ := by
  rcases le_total 0 (x 2) with hz | hz
  · rcases le_total 0 (x 1) with hq | hq
    · rcases le_total (x 0) 0 with hp | hp
      · exact memC_three x ⟨3, by norm_num⟩ 3 4 8 (x 1) (-x 0) (x 2)
          (by linarith) (by linarith) (by linarith) rfl rfl rfl
          (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)
      · rcases le_total (x 1) (x 0) with h1 | h1
        · exact memC_three x ⟨0, by norm_num⟩ 0 1 8 (x 0 - x 1) (x 1) (x 2)
            (by linarith) (by linarith) (by linarith) rfl rfl rfl
            (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)
        · rcases le_total (x 1) (2 * x 0) with h2 | h2
          · exact memC_three x ⟨1, by norm_num⟩ 1 2 8 (2 * x 0 - x 1) (x 1 - x 0) (x 2)
              (by linarith) (by linarith) (by linarith) rfl rfl rfl
              (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)
          · exact memC_three x ⟨2, by norm_num⟩ 2 3 8 (x 0) (x 1 - 2 * x 0) (x 2)
              (by linarith) (by linarith) (by linarith) rfl rfl rfl
              (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)
    · rcases le_total 0 (x 0) with hp | hp
      · exact memC_three x ⟨7, by norm_num⟩ 7 0 8 (-x 1) (x 0) (x 2)
          (by linarith) (by linarith) (by linarith) rfl rfl rfl
          (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)
      · rcases le_total (x 0) (x 1) with h1 | h1
        · exact memC_three x ⟨4, by norm_num⟩ 4 5 8 (x 1 - x 0) (-x 1) (x 2)
            (by linarith) (by linarith) (by linarith) rfl rfl rfl
            (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)
        · rcases le_total (2 * x 0) (x 1) with h2 | h2
          · exact memC_three x ⟨5, by norm_num⟩ 5 6 8 (x 1 - 2 * x 0) (x 0 - x 1) (x 2)
              (by linarith) (by linarith) (by linarith) rfl rfl rfl
              (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)
          · exact memC_three x ⟨6, by norm_num⟩ 6 7 8 (-x 0) (2 * x 0 - x 1) (x 2)
              (by linarith) (by linarith) (by linarith) rfl rfl rfl
              (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)
  · rcases le_total 0 (x 1) with hq | hq
    · rcases le_total (x 0) 0 with hp | hp
      · exact memC_three x ⟨11, by norm_num⟩ 3 4 9 (x 1) (-x 0) (-x 2)
          (by linarith) (by linarith) (by linarith) rfl rfl rfl
          (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)
      · rcases le_total (x 1) (x 0) with h1 | h1
        · exact memC_three x ⟨8, by norm_num⟩ 0 1 9 (x 0 - x 1) (x 1) (-x 2)
            (by linarith) (by linarith) (by linarith) rfl rfl rfl
            (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)
        · rcases le_total (x 1) (2 * x 0) with h2 | h2
          · exact memC_three x ⟨9, by norm_num⟩ 1 2 9 (2 * x 0 - x 1) (x 1 - x 0) (-x 2)
              (by linarith) (by linarith) (by linarith) rfl rfl rfl
              (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)
          · exact memC_three x ⟨10, by norm_num⟩ 2 3 9 (x 0) (x 1 - 2 * x 0) (-x 2)
              (by linarith) (by linarith) (by linarith) rfl rfl rfl
              (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)
    · rcases le_total 0 (x 0) with hp | hp
      · exact memC_three x ⟨15, by norm_num⟩ 7 0 9 (-x 1) (x 0) (-x 2)
          (by linarith) (by linarith) (by linarith) rfl rfl rfl
          (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)
      · rcases le_total (x 0) (x 1) with h1 | h1
        · exact memC_three x ⟨12, by norm_num⟩ 4 5 9 (x 1 - x 0) (-x 1) (-x 2)
            (by linarith) (by linarith) (by linarith) rfl rfl rfl
            (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)
        · rcases le_total (2 * x 0) (x 1) with h2 | h2
          · exact memC_three x ⟨13, by norm_num⟩ 5 6 9 (x 1 - 2 * x 0) (x 0 - x 1) (-x 2)
              (by linarith) (by linarith) (by linarith) rfl rfl rfl
              (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)
          · exact memC_three x ⟨14, by norm_num⟩ 6 7 9 (-x 0) (2 * x 0 - x 1) (-x 2)
              (by linarith) (by linarith) (by linarith) rfl rfl rfl
              (by funext k; fin_cases k <;> simp [vecR, V] <;> ring)

theorem fan_ex : IsSmoothCompleteFan V C where
  injective := fun i j h => inj_table i j h
  card_eq := by
    intro σ hσ
    obtain ⟨a, rfl⟩ := mem_C.mp hσ
    exact card_table a
  smooth := by
    intro σ hσ
    obtain ⟨a, rfl⟩ := mem_C.mp hσ
    rw [Submodule.eq_top_iff']
    intro x
    have hsingle : ∀ k : Fin 3, (fun j => if k = j then (1 : ℤ) else 0) ∈
        Submodule.span ℤ (V '' ((coneF a : Finset (Fin 10)) : Set (Fin 10))) := by
      intro k
      obtain ⟨hsupp, hlin⟩ := inv_table a k
      have heq : (fun j => if k = j then (1 : ℤ) else 0) = ∑ i, invF a.val k.val i.val • V i := by
        funext c
        have := hlin c
        simp only [lin10] at this
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [this]
        by_cases h : k = c
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [heq]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : inCone a.val i.val = true
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, mem_coneF.mpr hi, rfl⟩)
      · rw [hsupp i (by simpa using hi), zero_smul]
        exact Submodule.zero_mem _
    rw [pi_eq_sum_univ x]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hsingle k)
  ray_mem := by
    intro i
    obtain ⟨a, ha⟩ := ray_table i
    exact ⟨coneF a, mem_C.mpr ⟨a, rfl⟩, mem_coneF.mpr ha⟩
  complete := complete_ex
  meet := by
    intro σ hσ τ hτ
    obtain ⟨a, rfl⟩ := mem_C.mp hσ
    obtain ⟨b, rfl⟩ := mem_C.mp hτ
    refine meet_of_sep V _ _ (fun k => (sepF a.val b.val k : ℝ)) ?_ ?_ ?_
    · intro i hi hit
      rw [dot_cast]
      exact_mod_cast (meet_table a b i).1 (mem_coneF.mp hi) (not_mem_coneF.mp hit)
    · intro i hi hit
      rw [dot_cast]
      exact_mod_cast (meet_table a b i).2.1 (mem_coneF.mp hi) (mem_coneF.mp hit)
    · intro j hj hjs
      rw [dot_cast]
      exact_mod_cast (meet_table a b j).2.2 (mem_coneF.mp hj) (not_mem_coneF.mp hjs)

theorem proj_ex : IsProjective V C := by
  refine ⟨fun i => ((![1, 1, 2, 2, 3, 2, 2, 1, 1, 1] i : ℤ) : ℝ), ?_⟩
  intro σ hσ
  obtain ⟨a, rfl⟩ := mem_C.mp hσ
  refine ⟨fun k => (tab3 mT a.val k : ℝ), ?_, ?_⟩
  · intro i hi
    rw [dot_cast]
    dsimp only
    exact_mod_cast (proj_table a i).1 (mem_coneF.mp hi)
  · intro i hi
    rw [dot_cast]
    dsimp only
    exact_mod_cast (proj_table a i).2 (not_mem_coneF.mp hi)

/-! ## The lattice point `h` lies in the Mori cone -/

def hZ : Fin 10 → ℤ := ![1, -1, 1, -1, 1, -1, 1, -1, 0, 0]

/-- The relation `e p + e q - 2 e m` of the pair `{p, q}` whose sum is `2 v m`. -/
def rel (p m q : Fin 10) : Fin 10 → ℝ :=
  fun i => (if i ∈ ({p, q} : Finset (Fin 10)) then (1 : ℝ) else 0) -
    (if i = m then 2 else 0)

def pP : Fin 4 → Fin 10 := ![0, 2, 4, 6]
def pM : Fin 4 → Fin 10 := ![1, 3, 5, 7]
def pQ : Fin 4 → Fin 10 := ![2, 4, 6, 0]
def aT : Fin 4 → Fin 16 := ![0, 2, 4, 6]

theorem pair_table : ∀ j : Fin 4,
    (¬ ∃ a : Fin 16, ({pP j, pQ j} : Finset (Fin 10)) ⊆ coneF a) ∧
    (∀ Q ∈ ({pP j, pQ j} : Finset (Fin 10)).powerset,
      Q ≠ {pP j, pQ j} → ∃ a : Fin 16, Q ⊆ coneF a) ∧
    pM j ∈ coneF (aT j) := by
  decide +kernel

theorem rel_mem (j : Fin 4) : rel (pP j) (pM j) (pQ j) ∈ primitiveRelations V C := by
  obtain ⟨hno, hsub, hmem⟩ := pair_table j
  refine ⟨{pP j, pQ j}, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨σ, hσ, hP⟩
    obtain ⟨a, rfl⟩ := mem_C.mp hσ
    exact hno ⟨a, hP⟩
  · intro Q hQ
    obtain ⟨a, ha⟩ := hsub Q (Finset.mem_powerset.mpr hQ.1) (ne_of_ssubset hQ)
    exact ⟨coneF a, mem_C.mpr ⟨a, rfl⟩, ha⟩
  · refine ⟨coneF (aT j), mem_C.mpr ⟨_, rfl⟩, fun i => if i = pM j then 2 else 0,
      fun i => ?_, fun i hi => ?_, ?_, rfl⟩
    · show (0:ℝ) ≤ if i = pM j then 2 else 0
      split_ifs <;> norm_num
    · have : i ≠ pM j := by rintro rfl; exact hi hmem
      simp [this]
    · rw [sum_eval]
      fin_cases j <;> (funext k; fin_cases k <;> simp [pP, pQ, pM, vecR, V, Finset.sum_pair] <;> norm_num)

theorem h_mem : (fun i => (hZ i : ℝ)) ∈ moriCone V C := by
  have hr : ∀ j : Fin 4, rel (pP j) (pM j) (pQ j) ∈ PointedCone.hull ℝ (primitiveRelations V C) :=
    fun j => PointedCone.subset_hull (R := ℝ) (rel_mem j)
  have hsum : (fun i => (hZ i : ℝ)) =
      ∑ j : Fin 4, ((1 / 2 : NNReal) • rel (pP j) (pM j) (pQ j)) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_four, rel, NNReal.smul_def, smul_eq_mul]
    fin_cases i <;> simp [hZ, pP, pM, pQ] <;> norm_num
  show _ ∈ (PointedCone.hull ℝ (primitiveRelations V C) : Set (Fin 10 → ℝ))
  rw [hsum, SetLike.mem_coe]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hr j)

/-! ## The invariant: coordinate sum `≥ 0`, and coordinate 1 even when the sum vanishes -/

def Q (x : Fin 10 → ℝ) : Prop := 0 ≤ ∑ i, x i ∧ (∑ i, x i = 0 → ∃ k : ℤ, x 1 = 2 * k)

theorem Q_rel {r : Fin 10 → ℝ} (hr : r ∈ primitiveRelations V C) : Q r := by
  obtain ⟨P, -, τ, hτ, c, hc0, hcs, hsum, rfl⟩ := hr
  obtain ⟨a, rfl⟩ := mem_C.mp hτ
  set μ : Fin 3 → ℝ := fun k => (tab3 muT a.val k : ℝ)
  set ν : Fin 3 → ℝ := fun k => (tab3 nuT a.val k : ℝ)
  have hμ1 : ∀ i ∈ coneF a, dot μ (vecR V i) = 1 := fun i hi => by
    rw [dot_cast]; exact_mod_cast (gauge_table a i).1 (mem_coneF.mp hi)
  have hμle : ∀ i, dot μ (vecR V i) ≤ 1 := fun i => by
    rw [dot_cast]; exact_mod_cast (gauge_table a i).2.1
  have hν : ∀ i ∈ coneF a, dot ν (vecR V i) = if i = 1 then 1 else 0 := fun i hi => by
    rw [dot_cast]
    have := (gauge_table a i).2.2.1 (mem_coneF.mp hi)
    rw [this]
    by_cases h : i = 1
    · subst h; simp
    · have : i.val ≠ 1 := fun h' => h (Fin.ext h')
      simp [*]
  -- the c-sums through μ and ν
  have hcμ : ∑ j, c j = ∑ i ∈ P, dot μ (vecR V i) := by
    rw [← dot_finsum, hsum, dot_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ coneF a
    · rw [hμ1 j hj, mul_one]
    · rw [hcs j hj, zero_mul]
  have hcν : c 1 = ∑ i ∈ P, dot ν (vecR V i) := by
    rw [← dot_finsum, hsum, dot_sum]
    rw [Finset.sum_eq_single (1 : Fin 10)]
    · by_cases h1 : (1 : Fin 10) ∈ coneF a
      · rw [hν 1 h1]; simp
      · rw [hcs 1 h1]; simp
    · intro j _ hj
      by_cases hjc : j ∈ coneF a
      · rw [hν j hjc, if_neg hj, mul_zero]
      · rw [hcs j hjc, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsumr : ∑ i, ((if i ∈ P then (1 : ℝ) else 0) - c i) =
      ∑ i ∈ P, (1 - dot μ (vecR V i)) := by
    rw [Finset.sum_sub_distrib, hcμ, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.univ_inter]
  refine ⟨?_, fun h0 => ?_⟩
  · rw [hsumr]; exact Finset.sum_nonneg fun i _ => by linarith [hμle i]
  · rw [hsumr] at h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by linarith [hμle i]).mp h0
    have heven : ∀ i ∈ P, Even ((if i.val = 1 then 1 else 0) - idot (tab3 nuT a.val) (V i)) := by
      intro i hi
      have hm : idot (tab3 muT a.val) (V i) = 1 := by
        have := hall i hi
        have h' : dot μ (vecR V i) = 1 := by linarith
        rw [dot_cast] at h'; exact_mod_cast h'
      exact Int.even_iff.mpr ((gauge_table a i).2.2.2 hm)
    obtain ⟨k, hk⟩ := Finset.even_sum _ heven
    refine ⟨k, ?_⟩
    have hind : (if (1 : Fin 10) ∈ P then (1 : ℝ) else 0) =
        ∑ i ∈ P, (if i.val = 1 then (1 : ℝ) else 0) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : P.filter (fun i : Fin 10 => i.val = 1) = if (1 : Fin 10) ∈ P then {1} else ∅ := by
        ext i
        constructor
        · intro hi
          obtain ⟨hiP, hi1⟩ := Finset.mem_filter.mp hi
          have : i = 1 := Fin.ext hi1
          subst this; simp [hiP]
        · intro hi
          split_ifs at hi with h
          · rw [Finset.mem_singleton] at hi; subst hi; simp [h]
          · simp at hi
      rw [this]; split_ifs <;> simp
    show (if (1 : Fin 10) ∈ P then (1 : ℝ) else 0) - c 1 = 2 * k
    rw [hind, hcν, ← Finset.sum_sub_distrib]
    have hcast : ∀ i ∈ P, (if i.val = 1 then (1 : ℝ) else 0) - dot ν (vecR V i) =
        (((if i.val = 1 then 1 else 0) - idot (tab3 nuT a.val) (V i) : ℤ) : ℝ) := by
      intro i _
      rw [dot_cast]; push_cast; split_ifs <;> simp
    rw [Finset.sum_congr rfl hcast, ← Int.cast_sum, hk]
    push_cast; ring

theorem Q_closure {x : Fin 10 → ℝ} (hx : x ∈ AddSubmonoid.closure (primitiveRelations V C)) :
    Q x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy => exact Q_rel hy
  | zero => exact ⟨by simp, fun _ => ⟨0, by simp⟩⟩
  | add y z _ _ hy hz =>
    obtain ⟨hy0, hy1⟩ := hy
    obtain ⟨hz0, hz1⟩ := hz
    have hs : ∑ i, (y + z) i = ∑ i, y i + ∑ i, z i := by
      simp [Finset.sum_add_distrib]
    refine ⟨by rw [hs]; linarith, fun h => ?_⟩
    rw [hs] at h
    obtain ⟨k, hk⟩ := hy1 (by linarith)
    obtain ⟨l, hl⟩ := hz1 (by linarith)
    exact ⟨k + l, by simp [hk, hl]; push_cast; ring⟩

theorem h_not_mem : (fun i => (hZ i : ℝ)) ∉ AddSubmonoid.closure (primitiveRelations V C) := by
  intro hmem
  obtain ⟨-, h1⟩ := Q_closure hmem
  obtain ⟨k, hk⟩ := h1 (by norm_num [Fin.sum_univ_succ, hZ])
  have : (2 * k : ℤ) = -1 := by
    have : ((2 * k : ℤ) : ℝ) = -1 := by push_cast; rw [← hk]; simp [hZ]
    exact_mod_cast this
  omega

end OMA.S_mo_368555.Ex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368555.main) := by
  intro hmain
  exact OMA.S_mo_368555.Ex.h_not_mem (hmain (Fin 10) OMA.S_mo_368555.Ex.V OMA.S_mo_368555.Ex.C OMA.S_mo_368555.Ex.fan_ex OMA.S_mo_368555.Ex.proj_ex OMA.S_mo_368555.Ex.hZ OMA.S_mo_368555.Ex.h_mem)
