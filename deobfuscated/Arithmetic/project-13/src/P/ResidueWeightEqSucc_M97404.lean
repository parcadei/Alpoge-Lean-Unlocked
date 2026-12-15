import P.SubmodulePreorder_M60356

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

variable {p : ℕ} [Fact p.Prime]

private theorem lifted_field_basis_of_diagonal_residues {A σ : Type} [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A (witt_vector_ring p)) (f : σ → A)
    (α₀ : σ) (hd : ∀ α, (w α (f α)).coeff 0 ≠ 0)
    (ho : ∀ α, α ≠ α₀ → ∀ β, β ≠ α → (w α (f β)).coeff 0 = 0) : IntegralDifferentialBasis w := by
  unfold IntegralDifferentialBasis
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ β, ∑ α, g α * (w α (f β)).coeff 0 = 0 := fun β => by
    simpa [Finset.sum_apply] using congrFun hg (f β)
  have h0 : g α₀ = 0 := by
    have := ev α₀
    rw [Finset.sum_eq_single α₀ (fun α _ hα => by rw [ho α hα α₀ (Ne.symm hα), mul_zero])
        (by simp)] at this
    exact (mul_eq_zero.1 this).resolve_right (hd α₀)
  intro β
  by_cases hβ : β = α₀
  · exact hβ ▸ h0
  have := ev β
  rw [Finset.sum_eq_single β (fun α _ hα => by
      by_cases h : α = α₀
      · rw [h, h0, zero_mul]
      · rw [ho α h β (Ne.symm hα), mul_zero]) (by simp)] at this
  exact (mul_eq_zero.1 this).resolve_right (hd β)

private theorem lifted_basis_of_coeff_zero_ne_zero {A : Type} (v : A → witt_vector_ring p) (a : A) (ha : (v a).coeff 0 ≠ 0) :
    IntegralDifferentialBasis (Matrix.of fun (_ : Unit) => v) :=
  lifted_field_basis_of_diagonal_residues _ (fun _ => a) () (fun _ => ha) (fun _ h => absurd rfl h)

private theorem prime_dvd_of_zero_witt_coeff (x : witt_vector_ring p) (h : x.coeff 0 = 0) : (p : witt_vector_ring p) ∣ x := by
  by_cases hx : x = 0
  · exact hx ▸ dvd_zero _
  obtain ⟨k, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
  cases k with
  | zero => simp at h; exact absurd h hb
  | succ k => exact ⟨(p : witt_vector_ring p) ^ k * b, by ring⟩

private theorem exists_indep_uniform_split (n : ℕ) (x : witt_vector_ring p) : ∃ t : ℕ → padic_matrix_set_transform p,
    (p : witt_vector_ring p) ^ n ∣ x - ∑ c ∈ Finset.range n,
        (p : witt_vector_ring p) ^ c * WittVector.teichmuller p (t c) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, y, hy⟩ := ih
    obtain ⟨z, hz⟩ := prime_dvd_of_zero_witt_coeff (y - WittVector.teichmuller p (y.coeff 0)) (by
      have := (WittVector.constantCoeff (p := p) (R := padic_matrix_set_transform p)).map_sub y
          (WittVector.teichmuller p (y.coeff 0))
      simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
          sub_self] at this
      exact this)
    refine ⟨fun c => if c < n then t c else y.coeff 0, z, ?_⟩
    have e : ∑ c ∈ Finset.range n, (p : witt_vector_ring p) ^ c * WittVector.teichmuller p
        (if c < n then t c else y.coeff 0) =
        ∑ c ∈ Finset.range n, (p : witt_vector_ring p) ^ c * WittVector.teichmuller p (t c) :=
      Finset.sum_congr rfl fun c hc => by rw [ite_eq_left (Finset.mem_range.1 hc)]
    simp only [Finset.sum_range_succ, e, lt_irrefl, ite_false]
    calc x - (∑ c ∈ Finset.range n, (p : witt_vector_ring p) ^ c * WittVector.teichmuller p (t c) +
          (p : witt_vector_ring p) ^ n * WittVector.teichmuller p (y.coeff 0))
        = (p : witt_vector_ring p) ^ n * (y - WittVector.teichmuller p (y.coeff 0)) := by
          rw [← sub_sub, hy]; ring
      _ = (p : witt_vector_ring p) ^ (n + 1) * z := by rw [hz]; ring

section ObservableFiltrationHypotheses
variable {A J : Type} [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ}

private def witt_linear_combination (a : A) (k : J → A) (s : J → witt_vector_ring p) (l : A) : witt_vector_ring p :=
  (if l = a then 1 else 0) + ∑ j, if k j = l then s j else 0

private def witt_coordinate_row_1 (k : J → A) (s : J → witt_vector_ring p) (b : Fin N × J) : A ⊕ (Fin N × J) → witt_vector_ring p :=
  Sum.elim (fun l => if k b.2 = l then s b.2 else 0) fun b' => if b' = b then 1 else 0

private def witt_relation_matrix (a : A) (k : J → A) (s : J → witt_vector_ring p) :
    Matrix (Option (Fin N × J)) (A ⊕ (Fin N × J)) (witt_vector_ring p) :=
  Matrix.of fun α => α.elim (Sum.elim (witt_linear_combination a k s) 0) (witt_coordinate_row_1 k s)

private def witt_relation_matrix_1 (a : A) (k : J → A) (s : J → witt_vector_ring p) (i : Fin N) (t : Finset J) :
    Matrix (Option J) (A ⊕ (Fin N × J)) (witt_vector_ring p) :=
  Matrix.of fun α => α.elim (Sum.elim (witt_linear_combination a k s) 0 - ∑ j ∈ t, witt_coordinate_row_1 k s (i, j)) fun j =>
      witt_coordinate_row_1 k s (i, j)

private def integer_relation_row (a : A) (i : Fin N) : A ⊕ (Fin N × J) → ℤ :=
  Sum.elim (fun l => if l = a then 1 else 0) fun b => if b.1 = i then -1 else 0

variable {a : A} {k : J → A} {s : J → witt_vector_ring p}

omit [Fintype J] in
private theorem witt_row_constant_coeff_zero (hka : ∀ j, k j = a → s j = 0) (b : Fin N × J) :
    (witt_coordinate_row_1 k s b (.inl a)).coeff 0 = 0 := by
  by_cases h : k b.2 = a
  · simp [witt_coordinate_row_1, h, hka _ h]
  · simp [witt_coordinate_row_1, h]

omit [DecidableEq J] in
private theorem witt_linear_combination_self (hka : ∀ j, k j = a → s j = 0) : witt_linear_combination a k s a = 1 := by
  simp only [witt_linear_combination, ite_true]
  rw [Finset.sum_eq_zero fun j _ => by by_cases h : k j = a <;> simp [h, hka], add_zero]

private theorem lifted_basis_witt_matrix (hka : ∀ j, k j = a → s j = 0) :
    IntegralDifferentialBasis (witt_relation_matrix (N := N) a k s) := by
  refine lifted_field_basis_of_diagonal_residues _ (fun α => α.elim (.inl a) .inr) none
      (fun α => ?_) fun α hα β hβ => ?_
  · cases α with
    | none => simp [witt_relation_matrix, witt_linear_combination_self hka]
    | some b => simp [witt_relation_matrix, witt_coordinate_row_1]
  · cases α with
    | none => exact absurd rfl hα
    | some b =>
      cases β with
      | none => simpa [witt_relation_matrix] using witt_row_constant_coeff_zero hka b
      | some b' =>
        have hb : b' ≠ b := fun h => hβ (congrArg some h)
        simp [witt_relation_matrix, witt_coordinate_row_1, hb]

private theorem witt_relation_matrix_lifted_basis (hka : ∀ j, k j = a → s j = 0) (i : Fin N) (t : Finset J) :
    IntegralDifferentialBasis (witt_relation_matrix_1 a k s i t) := by
  refine lifted_field_basis_of_diagonal_residues _ (fun α => α.elim (.inl a) fun j => .inr (i, j)) none (fun α => ?_)
    fun α hα β hβ => ?_
  · cases α with
    | none =>
      have : ∑ j ∈ t, witt_coordinate_row_1 k s (i, j) (.inl a) = 0 := Finset.sum_eq_zero fun j _ => by
        by_cases h : k j = a
        · simp [witt_coordinate_row_1, h, hka _ h]
        · simp [witt_coordinate_row_1, h]
      simp [witt_relation_matrix_1, witt_linear_combination_self hka, Finset.sum_apply, this]
    | some j => simp [witt_relation_matrix_1, witt_coordinate_row_1]
  · cases α with
    | none => exact absurd rfl hα
    | some j =>
      cases β with
      | none => simpa [witt_relation_matrix_1] using witt_row_constant_coeff_zero hka (i, j)
      | some j' =>
        have hj : j' ≠ j := fun h => hβ (congrArg some h)
        simp [witt_relation_matrix_1, witt_coordinate_row_1, hj]

private theorem witt_relation_insert (i : Fin N) {t : Finset J} {j : J} (hj : j ∉ t) :
    (witt_relation_matrix_1 a k s i t).updateRow none
        (witt_relation_matrix_1 a k s i t none + ((p : witt_vector_ring p) ^ 0 * -1) • witt_relation_matrix_1 a k s i t (some j)) =
      witt_relation_matrix_1 a k s i (insert j t) := by
  refine Matrix.ext fun α β => ?_
  cases α with
  | none =>
    simp only [Matrix.updateRow_self, witt_relation_matrix_1, Matrix.of_apply, Option.elim, Finset.sum_insert hj,
        Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, pow_zero, one_mul, smul_eq_mul]
    ring
  | some j' => simp [witt_relation_matrix_1, Matrix.updateRow_ne]

private theorem witt_relation_univ (i : Fin N) :
    witt_relation_matrix_1 a k s i Finset.univ none = fun β => ((integer_relation_row (J := J) a i β : ℤ) : witt_vector_ring p) := by
  funext β
  cases β with
  | inl l =>
    simp only [witt_relation_matrix_1, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inl,
        Finset.sum_apply, witt_coordinate_row_1,
      witt_linear_combination, integer_relation_row]
    split_ifs <;> simp
  | inr b =>
    simp only [witt_relation_matrix_1, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inr,
        Finset.sum_apply, witt_coordinate_row_1,
      integer_relation_row, Pi.zero_apply, zero_sub]
    by_cases h : b.1 = i
    · rw [ite_eq_left h, Finset.sum_eq_single b.2
          (fun j _ hj => ite_eq_right fun e => hj (by rw [e])) (by simp)]
      simp [Prod.ext_iff, h]
    · rw [ite_eq_right h, Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (by rw [e])]
      simp
end ObservableFiltrationHypotheses

section Rule
variable [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {ρ : local_measure_index W n} {κ : ℝ}

private def distinguished_coordinate_weight {σ : Type} (j₀ : Fin n) (e : σ → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j₀ then e q.1 else 0

private theorem coordinate_weight_sum {σ ι : Type} (j₀ : Fin n) (e : ι → σ → ℝ≥0) (t : Finset ι) :
    distinguished_coordinate_weight j₀ (∑ i ∈ t, e i) = ∑ i ∈ t, distinguished_coordinate_weight j₀ (e i) := by
  funext q
  simp only [distinguished_coordinate_weight, Finset.sum_apply]
  split_ifs <;> simp

private theorem coordinate_smul {σ : Type} (j₀ : Fin n) (c : ℝ≥0) (e : σ → ℝ≥0) :
    distinguished_coordinate_weight j₀ (c • e) = c • distinguished_coordinate_weight j₀ e := by
  funext q
  simp only [distinguished_coordinate_weight, Pi.smul_apply]
  split_ifs <;> simp

private theorem coordinate_weight_one_eq_sum_single {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n) :
    distinguished_coordinate_weight j₀ (fun _ : σ => (1 : ℝ≥0)) = ∑ α, distinguished_coordinate_weight j₀ (Pi.single α 1) := by
  rw [← coordinate_weight_sum]
  congr 1
  funext β
  simp [Finset.sum_apply, Pi.single_apply]

private theorem coordinate_weight_pairing {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n)
    (e e' : σ → ℝ≥0) :
    ∑ x, ∑ y, (distinguished_coordinate_weight j₀ e x : ℝ) * number_field_zeta_condition.sum_100 σ n κ x y * (distinguished_coordinate_weight j₀ e' y : ℝ) =
      ((j₀ : ℕ) + 1) * κ * ∑ α, (e α : ℝ) * e' α := by
  simp only [distinguished_coordinate_weight, number_field_zeta_condition.sum_100, Fintype.sum_prod_type]
  simp [apply_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

private theorem rho_zero (hρ : SumPullbackCompatibility ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    (E : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (hE : siegel_uniformization_1 fun ω α => E α ω)
    (hw : IntegralDifferentialBasis w) :
    ρ E w 0 = 0 := by
  simpa [MetricCone.zero_smul'] using hρ.smul E w 0 0 hE hw

omit [NeZero p] in
private theorem additive_maps_agree_on_sum {X X' ι : Type} (Φ : (X → ℝ≥0) → W.M.F) (Φ' : (X' → ℝ≥0) → W.M.F)
    (add : ∀ a b, Φ (a + b) = Φ a ⊞₂ Φ b) (add' : ∀ a b, Φ' (a + b) = Φ' a ⊞₂ Φ' b)
    (zero : Φ 0 = Φ' 0)
    (c : ι → X → ℝ≥0) (c' : ι → X' → ℝ≥0) (hc : ∀ i, Φ (c i) = Φ' (c' i)) (t : Finset ι) :
    Φ (∑ i ∈ t, c i) = Φ' (∑ i ∈ t, c' i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add, add', hc, ih]

private theorem siegel_basis_coordinate_bound (hρ : SumPullbackCompatibility ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ] [DecidableEq σ]
    (E : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (hE : siegel_uniformization_1 fun ω α => E α ω)
    (hw : IntegralDifferentialBasis w) (α : σ)
    (j₀ : Fin n) :
    ρ E w (distinguished_coordinate_weight j₀ (Pi.single α 1)) =
        ρ E (Matrix.of fun _ : Unit => w α) (Pi.single ((), j₀) 1) := by
  let i : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have hi : ∀ u, i u = α := fun _ => rfl
  rw [hρ.sub E w i _ hE hw fun q hq => ?_]
  · congr 1
    funext q
    simp [distinguished_coordinate_weight, Pi.single_apply, Prod.ext_iff, hi]
  · have : q.1 ≠ α := fun h => hq ⟨(), h.symm⟩
    simp [distinguished_coordinate_weight, this]

private theorem lifted_weight_comparison (hρ : SumPullbackCompatibility ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    [DecidableEq σ] (E : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p))
        (hE : siegel_uniformization_1 fun ω α => E α ω)
    (hw : IntegralDifferentialBasis w) (j₀ : Fin n) (e e' : σ → ℝ≥0) :
    dist (ρ E w (distinguished_coordinate_weight j₀ e)) (ρ E w (distinguished_coordinate_weight j₀ e')) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * ∑ α, ((e α : ℝ) - e' α) ^ 2 := by
  rw [dist_sq_eq_pairing, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw,
      coordinate_weight_pairing,
    coordinate_weight_pairing, coordinate_weight_pairing]
  have e : ∑ α, ((e α : ℝ) - e' α) ^ 2 = ∑ α, (e α : ℝ) * e α + ∑ α, (e' α : ℝ) * e' α -
      2 * ∑ α, (e α : ℝ) * e' α := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

private theorem siegel_uniform_extension (hρ : SumPullbackCompatibility ζ ρ κ) {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B]
    [DecidableEq B] (Z : A → characteristic_locus → ZMod (p ^ n)) (E : A ⊕ B → characteristic_locus → ZMod (p ^ n))
        (h_subset_72 : ∀ l, E (.inl l) = Z l)
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (hE : siegel_uniformization_1 fun ω α => E α ω) (v : A → witt_vector_ring p)
    (wed_100 : IntegralDifferentialBasis (Matrix.of fun _ : Unit => v)) (q : Unit × Fin n → ℝ≥0) :
    ρ Z (Matrix.of fun _ : Unit => v) q = ρ E (Matrix.of fun _ : Unit => Sum.elim v 0) q := by
  let L : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = .inl α then 1 else 0
  have pro_100 : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * E β ω = Z α ω := fun α ω => by
    simp [L, h_subset_72]
  have hZ' : siegel_uniformization_1 fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * E β ω := by simpa only [pro_100] using int_109
  have h := hρ.pull E L (Matrix.of fun _ : Unit => v) q hE hZ' wed_100
  simp only [pro_100] at h
  rw [h]
  congr 1
  funext u β
  cases β with
  | inl l => simp [L, Matrix.mul_apply]
  | inr b => simp [L, Matrix.mul_apply]

private theorem uniformization_sum_of_unit_coefficient (hρ : SumPullbackCompatibility ζ ρ κ) {A : Type} [Fintype A] [DecidableEq A]
    (E : A → characteristic_locus → ZMod (p ^ n)) (hE : siegel_uniformization_1 fun ω α => E α ω) (L : A → ℤ) (a : A) (ha : L a = 1)
    (q : Unit × Fin n → ℝ≥0) :
    (siegel_uniformization_1 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω) ∧
      ρ E (Matrix.of fun _ : Unit => fun β => ((L β : ℤ) : witt_vector_ring p)) q =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * E β ω) q := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    AddMonoidHom.mk' (fun v _ => ∑ β, (L β : ZMod (p ^ n)) * v β) fun v v' => by
      funext _
      simp [mul_add, Finset.sum_add_distrib]
  have hu : siegel_uniformization_1 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω :=
    hE.comp (PrimeLocalAnalysis.prime_condition_of_surjective f fun c => ⟨Pi.single a (c ()), funext fun _ => by
      simp [f, Pi.single_apply, ha]⟩)
  refine ⟨hu, ?_⟩
  have one : IntegralDifferentialBasis (1 : Matrix Unit Unit (witt_vector_ring p)) :=
    lifted_field_basis_of_diagonal_residues _ id () (fun _ => by simp) fun _ h => absurd rfl h
  have h := hρ.pull E (Matrix.of fun (_ : Unit) β => L β)
      (1 : Matrix Unit Unit (witt_vector_ring p)) q hE hu one
  simp only [Matrix.one_mul, Matrix.of_apply] at h
  rw [← hρ.base _ q hu, h]
  rfl
end Rule

section PlaceAveragingData
variable [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {ρ : local_measure_index W n} {κ : ℝ}
  {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ} {a : A} {k : J → A}
  {s : J → witt_vector_ring p}

private def extend_coordinate_weights_1 (i : Fin N) : Option (Fin N × J) → ℝ≥0 :=
  fun α => α.elim 1 fun b => if b.1 = i then 1 else 0

private def optional_weight (N : ℕ) : Option (Fin N × J) → ℝ≥0 := fun α => α.elim 1 fun _ => (N : ℝ≥0)⁻¹

private theorem witt_relation_weight (hρ : SumPullbackCompatibility ζ ρ κ) (E : A ⊕ (Fin N × J) → characteristic_locus → ZMod (p ^ n))
    (hE : siegel_uniformization_1 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N)
    (t : Finset J) :
    ρ E (witt_relation_matrix_1 a k s i t) (distinguished_coordinate_weight j₀ fun _ => 1) =
        ρ E (witt_relation_matrix_1 a k s i ∅) (distinguished_coordinate_weight j₀ fun _ => 1) := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [← ih, ← witt_relation_insert i hj]
    exact hρ.finite_polynomial_system_estimate E _ _ none (some j) 0 (-1) (by simp) hE
        (witt_relation_matrix_lifted_basis hka i t) fun _ => le_rfl

private theorem witt_relation_coordinate_weight_pullback (hρ : SumPullbackCompatibility ζ ρ κ) (E : A ⊕ (Fin N × J) → characteristic_locus → ZMod (p ^ n))
    (hE : siegel_uniformization_1 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N) :
    ρ E (witt_relation_matrix a k s) (distinguished_coordinate_weight j₀ (extend_coordinate_weights_1 i)) =
      ρ E (witt_relation_matrix_1 a k s i Finset.univ) (distinguished_coordinate_weight j₀ fun _ => 1) := by
  rw [witt_relation_weight hρ E hE hka j₀ i]
  let e : Option J ↪ Option (Fin N × J) :=
    ⟨Option.map fun j => (i, j), Option.map_injective fun _ _ h => (Prod.ext_iff.1 h).2⟩
  have he : ∀ α, e α = Option.map (fun j => (i, j)) α := fun _ => rfl
  rw [hρ.sub E _ e _ hE (lifted_basis_witt_matrix hka) fun q hq => ?_]
  · congr 1
    · funext α β
      cases α <;> simp [he, witt_relation_matrix, witt_relation_matrix_1]
    · funext q
      rcases q with ⟨α, j⟩
      cases α <;> simp [he, distinguished_coordinate_weight, extend_coordinate_weights_1]
  · rcases q with ⟨α, j⟩
    cases α with
    | none => exact absurd ⟨none, rfl⟩ hq
    | some b =>
      have : b.1 ≠ i := fun h => hq ⟨some b.2, by simp [he, ← h]⟩
      simp [distinguished_coordinate_weight, extend_coordinate_weights_1, this]

private theorem residue_weight_eq_succ (hρ : SumPullbackCompatibility ζ ρ κ) (E : A ⊕ (Fin (N + 1) × J) → characteristic_locus → ZMod (p ^ n))
    (hE : siegel_uniformization_1 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    ρ E (witt_relation_matrix a k s) (distinguished_coordinate_weight j₀ (optional_weight (N + 1))) =
      ((N : ℝ≥0) + 1)⁻¹ • ρ E (witt_relation_matrix a k s) (∑ i, distinguished_coordinate_weight j₀ (extend_coordinate_weights_1 i)) := by
  rw [← hρ.smul _ _ _ _ hE (lifted_basis_witt_matrix hka), ← coordinate_weight_sum, ← coordinate_smul]
  congr 2
  funext α
  cases α with
  | none =>
    simp only [optional_weight, extend_coordinate_weights_1, Option.elim, Pi.smul_apply, Finset.sum_apply,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [inv_mul_cancel₀ (by positivity)]
  | some b =>
    simp [optional_weight, extend_coordinate_weights_1, Finset.sum_apply]

private theorem witt_relation_uniformization_of_compatible (hρ : SumPullbackCompatibility ζ ρ κ) (Z : A → characteristic_locus → ZMod (p ^ n))
    (E : A ⊕ (Fin (N + 1) × J) → characteristic_locus → ZMod (p ^ n)) (h_subset_72 : ∀ l, E (.inl l) = Z l)
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω)
    (hE : siegel_uniformization_1 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    dist (ρ Z (Matrix.of fun _ : Unit => witt_linear_combination a k s) (Pi.single ((), j₀) 1))
        (ρ E (witt_relation_matrix a k s) (distinguished_coordinate_weight j₀ (optional_weight (N + 1)))) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * (Fintype.card J / (N + 1)) := by
  have wed_100 : IntegralDifferentialBasis (Matrix.of fun _ : Unit => witt_linear_combination a k s) :=
      lifted_basis_of_coeff_zero_ne_zero _ a (by simp [witt_linear_combination_self hka])
  rw [siegel_uniform_extension hρ Z E h_subset_72 int_109 hE _ wed_100,
    show (Matrix.of fun _ : Unit => Sum.elim (witt_linear_combination a k s) (0 : Fin (N + 1) × J → witt_vector_ring p)) =
      Matrix.of fun _ : Unit => witt_relation_matrix a k s none from rfl,
    ← siegel_basis_coordinate_bound hρ E _ hE (lifted_basis_witt_matrix hka) none j₀,
        lifted_weight_comparison hρ E _ hE (lifted_basis_witt_matrix hka)]
  congr 1
  rw [Fintype.sum_option]
  simp [optional_weight]
  field_simp
end PlaceAveragingData

theorem prime_residue_independence : witt_test_drop_derivation_estimates := by
  intro p _ _ W _ D S U lam m hU hI ok h_loc_17243 o ho ξ coordinate_values hξ h_loc_11991 A _ _ Z w int_109 hw _
  have hZ' : siegel_uniformization_1 fun ω α => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω) := uniformization_reduce_pow int_109 fun _ => by omega
  obtain ⟨a, ha⟩ : ∃ a, (w () a).coeff 0 ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact (show LinearIndependent _ _ from hw).ne_zero () (funext h)
  obtain ⟨u, hu⟩ := WittVector.isUnit_of_coeff_zero_ne_zero _ ha
  let w₀ : A → witt_vector_ring p := fun l => ((u⁻¹ : (witt_vector_ring p)ˣ) : witt_vector_ring p) * w () l
  have hw₀ : w₀ a = 1 := by simp [w₀, ← hu]
  have h_loc_14518 : IntegralDifferentialBasis (Matrix.of fun (α : Unit) l => ((u⁻¹ : (witt_vector_ring p)ˣ) : witt_vector_ring p) * w α l) :=
    lifted_basis_of_coeff_zero_ne_zero w₀ a (by rw [hw₀]; simp)
  choose t ht using fun l => exists_indep_uniform_split (m + 1) (w₀ l)
  let t' : A → ℕ → padic_matrix_set_transform p := fun l c => if l = a then 0 else t l c
  let k : A × Fin (m + 1) → A := Prod.fst
  let s : A × Fin (m + 1) → witt_vector_ring p := fun j =>
      (p : witt_vector_ring p) ^ (j.2 : ℕ) * WittVector.teichmuller p (t' j.1 j.2)
  have hka : ∀ j, k j = a → s j = 0 := fun j h => by simp [k, s, t', h]
  have symplectic_phase_eq : ∀ l, (p : witt_vector_ring p) ^ (m + 1) ∣ w₀ l - witt_linear_combination a k s l := fun l => by
    by_cases hl : l = a
    · rw [hl, hw₀, witt_linear_combination_self hka, sub_self]
      exact dvd_zero _
    · have e : witt_linear_combination a k s l = ∑ c ∈ Finset.range (m + 1),
          (p : witt_vector_ring p) ^ c * WittVector.teichmuller p (t l c) := by
        rw [← Fin.sum_univ_eq_sum_range (fun c =>
            (p : witt_vector_ring p) ^ c * WittVector.teichmuller p (t l c))]
        simp [witt_linear_combination, hl, k, s, t', Fintype.sum_prod_type]
      rw [e]
      exact ht l
  have residue_affine_eq : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ Z (Matrix.of fun _ : Unit => witt_linear_combination a k s) (Pi.single ((), ⟨o, ho⟩) 1) := by
    exact (hξ.2.unit Z w _ (fun _ => ((u⁻¹ : (witt_vector_ring p)ˣ) : witt_vector_ring p)) int_109 hw fun _ =>
        Units.isUnit _).symm.trans
      (hξ.1.1.congr Z _ _ _ int_109 h_loc_14518 fun _ l => symplectic_phase_eq l)
  have cast_lift_eq : coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => witt_linear_combination a k s)
        (Pi.single ((), Fin.last o) 1) := by
    exact (h_loc_11991.2.unit _ w _ (fun _ => ((u⁻¹ : (witt_vector_ring p)ˣ) : witt_vector_ring p)) hZ' hw fun _ =>
        Units.isUnit _).symm.trans
      (h_loc_11991.1.1.congr _ _ _ _ hZ' h_loc_14518 fun _ l => (pow_dvd_pow _ (by omega)).trans (symplectic_phase_eq l))
  rw [residue_affine_eq, cast_lift_eq]

  have key : ∀ N : ℕ, dist (coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => witt_linear_combination a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => witt_linear_combination a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 ≤
      4 * (((o : ℝ) + 1) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) * (Fintype.card (A × Fin (m + 1)) / (N + 1))) :=
          fun N => by
    obtain ⟨V, hY, -, -⟩ := hξ.1.1.scaled_box_comparison (B := Fin (N + 1) × (A × Fin (m + 1))) Z Z int_109 int_109
    have hY' : siegel_uniformization_1 fun ω α => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Sum.elim Z V α ω) :=
        uniformization_reduce_pow hY fun _ => by omega
    have exi_138 := lifted_basis_witt_matrix (N := N + 1) hka
    have d₁ := witt_relation_uniformization_of_compatible hξ.2 Z (Sum.elim Z V) (fun _ => rfl) int_109 hY hka ⟨o, ho⟩
    have d₂ := witt_relation_uniformization_of_compatible h_loc_11991.2 (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω))
      (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Sum.elim Z V α ω)) (fun _ => rfl) hZ' hY' hka
          (Fin.last o)
    beta_reduce at d₁ d₂
    simp only [Fin.val_last] at d₁ d₂
    have m₁ := residue_weight_eq_succ hξ.2 _ hY hka ⟨o, ho⟩
    have m₂ := residue_weight_eq_succ h_loc_11991.2 _ hY' hka (Fin.last o)
    beta_reduce at m₁ m₂
    have sta_101 : ξ (Sum.elim Z V) (witt_relation_matrix a k s) (distinguished_coordinate_weight ⟨o, ho⟩ (optional_weight (N + 1))) =
        coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Sum.elim Z V α ω)) (witt_relation_matrix a k s)
          (distinguished_coordinate_weight (Fin.last o) (optional_weight (N + 1))) := by
      rw [m₁, m₂]
      congr 1
      have z₁ := rho_zero hξ.2 _ _ hY exi_138
      have z₂ := rho_zero h_loc_11991.2 _ _ hY' exi_138
      beta_reduce at z₁ z₂
      refine additive_maps_agree_on_sum (fun b => ξ (Sum.elim Z V) (witt_relation_matrix a k s) b)
        (fun b => coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Sum.elim Z V α ω)) (witt_relation_matrix a k s) b)
        (fun b b' => hξ.2.add _ _ b b' hY exi_138) (fun b b' => h_loc_11991.2.add _ _ b b' hY' exi_138)
            (z₁.trans z₂.symm) _ _
        (fun i => ?_) Finset.univ
      have c₁ := witt_relation_coordinate_weight_pullback hξ.2 _ hY hka ⟨o, ho⟩ i
      have c₂ := witt_relation_coordinate_weight_pullback h_loc_11991.2 _ hY' hka (Fin.last o) i
      beta_reduce at c₁ c₂
      rw [c₁, c₂, coordinate_weight_one_eq_sum_single, coordinate_weight_one_eq_sum_single]
      have cf := witt_relation_matrix_lifted_basis hka i (Finset.univ : Finset (A × Fin (m + 1)))
      have y₁ := rho_zero hξ.2 _ _ hY cf
      have y₂ := rho_zero h_loc_11991.2 _ _ hY' cf
      beta_reduce at y₁ y₂
      refine additive_maps_agree_on_sum (fun b => ξ (Sum.elim Z V) (witt_relation_matrix_1 a k s i Finset.univ) b)
        (fun b => coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Sum.elim Z V α ω))
            (witt_relation_matrix_1 a k s i Finset.univ) b)
        (fun b b' => hξ.2.add _ _ b b' hY cf) (fun b b' => h_loc_11991.2.add _ _ b b' hY' cf)
            (y₁.trans y₂.symm) _ _
        (fun α => ?_) Finset.univ
      have r₁ := siegel_basis_coordinate_bound hξ.2 _ _ hY cf α ⟨o, ho⟩
      have r₂ := siegel_basis_coordinate_bound h_loc_11991.2 _ _ hY' cf α (Fin.last o)
      beta_reduce at r₁ r₂
      rw [r₁, r₂]
      cases α with
      | none =>
        rw [witt_relation_univ]
        have i₁ := uniformization_sum_of_unit_coefficient hξ.2 (Sum.elim Z V) hY (integer_relation_row a i) (.inl a) (by simp [integer_relation_row])
          (Pi.single ((), ⟨o, ho⟩) 1)
        have i₂ := uniformization_sum_of_unit_coefficient h_loc_11991.2 _ hY' (integer_relation_row a i) (.inl a) (by simp [integer_relation_row])
            (Pi.single ((), Fin.last o) 1)
        beta_reduce at i₁ i₂
        rw [i₁.2, i₂.2, S.eval_single_eq_coordinate ok.pf i₁.1 () ⟨o, ho⟩,
            S.eval_single_eq_coordinate ok.pf i₂.1 () (Fin.last o),
          Fin.val_last, ← S.filtration_up_trans (le_refl (o + 1)) (by omega : o + 1 ≤ m + 1)]
        exact congrArg (S.G (recursive_weight_bound U) (o + 1) (o + 1)) (funext fun ω => by
          simp only [Function.comp_apply, PrimeLocalAnalysis.prime_power_reduction_eq_cast_hom (by omega : o + 1 ≤ m + 1), map_sum,
              map_mul,
            map_intCast])
      | some j =>
        have leaf : IndependentDerivationEstimates (witt_coordinate_row_1 k s (i, j)) := by
          refine ⟨.inr (i, j), .inl j.1, j.2, t' j.1 j.2,
              Sum.inr_ne_inl, by simp [witt_coordinate_row_1], by simp [witt_coordinate_row_1, k, s],
            fun β h₁ h₂ => ?_⟩
          cases β with
          | inl l =>
            have : j.1 ≠ l := fun e => h₂ (by rw [e])
            simp [witt_coordinate_row_1, k, this]
          | inr b =>
            have : b ≠ (i, j) := fun e => h₁ (by rw [e])
            simp [witt_coordinate_row_1, this]
        exact (h_loc_17243 o ho ξ coordinate_values hξ h_loc_11991 (Sum.elim Z V)
            (Matrix.of fun _ : Unit => witt_coordinate_row_1 k s (i, j)) hY
          (lifted_basis_of_coeff_zero_ne_zero _ (.inr (i, j)) (by simp [witt_coordinate_row_1])) leaf).symm
    rw [sta_101] at d₁
    set x := ξ Z (Matrix.of fun _ : Unit => witt_linear_combination a k s) (Pi.single ((), ⟨o, ho⟩) 1)
    set x' := coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω))
        (Matrix.of fun _ : Unit => witt_linear_combination a k s)
      (Pi.single ((), Fin.last o) 1)
    set M := coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Sum.elim Z V α ω)) (witt_relation_matrix a k s)
      (distinguished_coordinate_weight (Fin.last o) (optional_weight (N + 1)))
    have exi_200 : dist x' x ≤ dist x' M + dist x M :=
        (dist_triangle x' M x).trans_eq (by rw [dist_comm M x])
    have two : ∀ d d₁ d₂ C : ℝ, 0 ≤ d → 0 ≤ d₁ → 0 ≤ d₂ → d ≤ d₁ + d₂ → d₁ ^ 2 = C → d₂ ^ 2 = C →
        d ^ 2 ≤ 4 * C :=
      fun d d₁ d₂ C h h₁ h₂ h₃ e₁ e₂ => by nlinarith [sq_nonneg (d₁ - d₂)]
    exact two _ _ _ _ dist_nonneg dist_nonneg dist_nonneg exi_200 d₂ d₁
  by_contra eva_108
  have hd : 0 < dist (coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => witt_linear_combination a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => witt_linear_combination a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 :=
    pow_pos (dist_pos.2 eva_108) 2
  obtain ⟨N, hN⟩ := exists_nat_gt
    (4 * (((o : ℝ) + 1) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) * Fintype.card (A × Fin (m + 1))) /
      dist (coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω))
          (Matrix.of fun _ : Unit => witt_linear_combination a k s)
        (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => witt_linear_combination a k s)
            (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2)
  rw [div_lt_iff₀ hd] at hN
  have e := key N
  rw [show ∀ c : ℝ, 4 * (((o : ℝ) + 1) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) * (c / (N + 1))) =
      4 * (((o : ℝ) + 1) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) * c) / (N + 1) from fun c => by ring,
    le_div_iff₀ (by positivity)] at e
  nlinarith

end w_arith.AllDegreesForm_1
