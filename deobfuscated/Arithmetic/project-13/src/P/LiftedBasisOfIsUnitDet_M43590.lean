import P.LiftedFieldBasisOne_M19389
import P.DistLeOfApproxMinimizers_M41287

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace residue_ring_matrix_bound

variable {p : ℕ} [Fact p.Prime]

theorem lifted_basis_of_is_unit_det {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (witt_vector_ring p)}
    (hM : IsUnit M.det) : IntegralDifferentialBasis M := by
  have dif_105 : IsUnit ((WittVector.constantCoeff : witt_vector_ring p →+* PrimeLocalAnalysis.padic_matrix_set_transform p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 dif_105)
  unfold IntegralDifferentialBasis
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem lifted_basis_diagonal_of_units {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → witt_vector_ring p}
    (hd : ∀ r, IsUnit (d r)) :
    IntegralDifferentialBasis (Matrix.diagonal d) :=
  lifted_basis_of_is_unit_det (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem is_unit_of_congr_one {v : witt_vector_ring p} (wed_100 : (p : witt_vector_ring p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := wed_100
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem weight_norm_add_le {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : norm_kronecker_eq_mul f (m + c) ≤ norm_kronecker_eq_mul f m := by
  unfold norm_kronecker_eq_mul
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem transvection_eq_update_row {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (s : witt_vector_ring p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (witt_vector_ring p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → witt_vector_ring p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases h_loc_8379 : l = y
      · subst h_loc_8379; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, h_loc_8379, Ne.symm hl, Ne.symm h_loc_8379]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def witt_unit_vector {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (witt_vector_ring p)ˣ) : ρ → witt_vector_ring p :=
  fun r => if r = x then (v : witt_vector_ring p) else if r = y then ((v⁻¹ : (witt_vector_ring p)ˣ) : witt_vector_ring p) else 1

theorem diagonal_transvection_factorization {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (v : (witt_vector_ring p)ˣ) :
    Matrix.diagonal (witt_unit_vector x y v) = Matrix.transvection x y (v : witt_vector_ring p) *
      (Matrix.transvection y x (-((v⁻¹ : (witt_vector_ring p)ˣ) : witt_vector_ring p)) *
          (Matrix.transvection x y (v : witt_vector_ring p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y
            (-1))))) := by
  rw [show Matrix.transvection x y (-1 : witt_vector_ring p) *
      (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 *
          (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have wed_100 : (v : witt_vector_ring p) * ((v⁻¹ : (witt_vector_ring p)ˣ) : witt_vector_ring p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, witt_unit_vector,
          Matrix.diagonal_apply]
    by_cases h_le_2154 : l = x
    · rw [h_le_2154]; simp [hxy.symm]
    · by_cases h_loc_8379 : l = y
      · rw [h_loc_8379]; simp [hxy, wed_100]
      · simp [Ne.symm h_le_2154, Ne.symm h_loc_8379]
  · by_cases h_loc_23522 : r = y
    · rw [h_loc_23522]
      simp only [Matrix.transvection_mul_apply_same,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, witt_unit_vector,
            Matrix.diagonal_apply]
      by_cases h_le_2154 : l = x
      · rw [h_le_2154]; simp [hxy.symm]
      · by_cases h_loc_8379 : l = y
        · rw [h_loc_8379]; simp [hxy, hxy.symm]
        · simp [Ne.symm h_le_2154, Ne.symm h_loc_8379]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ h_loc_23522,
        witt_unit_vector, Matrix.diagonal_apply, Matrix.one_apply, hrx, h_loc_23522, ite_false]

section weighted_witt_matrix_condition

variable [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} (ζ : IndependentSum W n) (ξ : local_measure_index W n)
  {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0)

def weighted_witt_matrix_condition (M : Matrix ρ ρ (witt_vector_ring p)) : Prop :=
  IsUnit M.det ∧ ∀ E : ρ → characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 (fun ω α => E α ω) → ξ E M b = ζ E b

def modular_lifting_condition_2 : Prop :=
  ∀ M : Matrix ρ ρ (witt_vector_ring p), weighted_witt_matrix_condition ζ ξ b M →
      ∀ (Z : ρ → characteristic_locus → ZMod (p ^ n)) (w : Matrix ρ ρ (witt_vector_ring p)),
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → ξ Z (M * w) b = ξ Z w b

def prime_field_condition_1 : Prop :=
  ∀ (x y : ρ) (c : ℕ) (t : PrimeLocalAnalysis.padic_matrix_set_transform p), x ≠ y →
    (∀ m, norm_kronecker_eq_mul (fun j => b (x, j)) (m + c) ≤ norm_kronecker_eq_mul (fun j => b (y, j)) m) →
    ∀ E : ρ → characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 (fun ω α => E α ω) →
      ξ E ((1 : Matrix ρ ρ (witt_vector_ring p)).updateRow x (Pi.single x (1 : witt_vector_ring p) +
        ((p : witt_vector_ring p) ^ c * WittVector.teichmuller p t) •
            (Pi.single y (1 : witt_vector_ring p) : ρ → witt_vector_ring p))) b = ζ E b

variable {ζ ξ b}

theorem wem_100 (h : SumUniformizationConditions ζ ξ) : weighted_witt_matrix_condition ζ ξ b 1 :=
  ⟨by simp, fun E hE => h.base E b hE⟩

theorem weighted_witt_matrix_condition.mul (hR : modular_lifting_condition_2 ζ ξ b) {M M' : Matrix ρ ρ (witt_vector_ring p)} (hM : weighted_witt_matrix_condition ζ ξ b M)
    (hM' : weighted_witt_matrix_condition ζ ξ b M') : weighted_witt_matrix_condition ζ ξ b (M * M') :=
  ⟨by rw [Matrix.det_mul]; exact hM.1.mul hM'.1, fun E hE => by
    rw [hR M hM E M' hE (lifted_basis_of_is_unit_det hM'.1)]; exact hM'.2 E hE⟩

theorem weighted_witt_matrix_condition.sqc_100 (h : SumUniformizationConditions ζ ξ) {M M' : Matrix ρ ρ (witt_vector_ring p)} (hM : weighted_witt_matrix_condition ζ ξ b M)
    (dif_105 : IsUnit M'.det)
    (hc : ∀ x y, (p : witt_vector_ring p) ^ n ∣ M x y - M' x y) : weighted_witt_matrix_condition ζ ξ b M' :=
  ⟨dif_105, fun E hE => (h.congr E M M' b hE (lifted_basis_of_is_unit_det hM.1) hc).symm.trans (hM.2 E hE)⟩

theorem weighted_transvection (hS : prime_field_condition_1 ζ ξ b) {x y : ρ} (hxy : x ≠ y)
    (hb : ∀ j, b (x, j) = b (y, j)) (c : ℕ)
    (t : PrimeLocalAnalysis.padic_matrix_set_transform p) : weighted_witt_matrix_condition ζ ξ b (Matrix.transvection x y
        ((p : witt_vector_ring p) ^ c * WittVector.teichmuller p t)) := by
  refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact isUnit_one, fun E hE => ?_⟩
  rw [transvection_eq_update_row hxy]
  exact hS x y c t hxy (fun m => by simp only [hb]; exact weight_norm_add_le _ m c) E hE

theorem residue_closure_of_moves (h : SumUniformizationConditions ζ ξ) (hR : modular_lifting_condition_2 ζ ξ b) (hS : prime_field_condition_1 ζ ξ b)
    {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (s : witt_vector_ring p) :
        weighted_witt_matrix_condition ζ ξ b (Matrix.transvection x y s) := by
  suffices key : ∀ d j, n ≤ j + d → ∀ s : witt_vector_ring p,
      weighted_witt_matrix_condition ζ ξ b (Matrix.transvection x y ((p : witt_vector_ring p) ^ j * s)) by
    simpa using key n 0 (by omega) s
  intro d
  induction d with
  | zero =>
    intro j hj s
    refine (wem_100 h).sqc_100 h (by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact
                                          isUnit_one) fun r l => ?_
    have hdvd : (p : witt_vector_ring p) ^ n ∣ (p : witt_vector_ring p) ^ j * s := (pow_dvd_pow _ (by omega)).mul_right s
    simp only [Matrix.transvection, Matrix.add_apply, sub_add_cancel_left, Matrix.single_apply]
    split_ifs <;> simp [hdvd]
  | succ d ih =>
    intro j hj s
    obtain ⟨s', hs'⟩ := residue_matrix_condition_2.prime_dvd_of_zero_witt_coeff
        (x := s - WittVector.teichmuller p (s.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    have hsplit : (p : witt_vector_ring p) ^ j * s =
        (p : witt_vector_ring p) ^ j * WittVector.teichmuller p (s.coeff 0) + (p : witt_vector_ring p) ^ (j + 1) * s' := by
      rw [pow_succ, mul_assoc, ← hs']; ring
    rw [hsplit, ← Matrix.transvection_mul_transvection_same _ _ hxy]
    exact (weighted_transvection hS hxy hb j _).mul hR (ih (j + 1) (by omega) s')

theorem weighted_diagonal_unit (h : SumUniformizationConditions ζ ξ) (hR : modular_lifting_condition_2 ζ ξ b) (hS : prime_field_condition_1 ζ ξ b) {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (v : (witt_vector_ring p)ˣ) :
        weighted_witt_matrix_condition ζ ξ b (Matrix.diagonal (witt_unit_vector x y v)) := by
  have T := residue_closure_of_moves h hR hS hxy hb
  have T' := residue_closure_of_moves h hR hS hxy.symm fun j => (hb j).symm
  rw [diagonal_transvection_factorization hxy]
  exact (T _).mul hR ((T' _).mul hR ((T _).mul hR ((T _).mul hR ((T' _).mul hR (T _)))))

theorem weighted_diagonal_prod (h : SumUniformizationConditions ζ ξ) (hR : modular_lifting_condition_2 ζ ξ b) {ι : Type} (s : Finset ι)
    (f : ι → ρ → witt_vector_ring p)
    (hf : ∀ k ∈ s, weighted_witt_matrix_condition ζ ξ b (Matrix.diagonal (f k))) :
    weighted_witt_matrix_condition ζ ξ b (Matrix.diagonal fun r => ∏ k ∈ s, f k r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wem_100 h
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    rw [← Matrix.diagonal_mul_diagonal]
    exact (hf k (Finset.mem_insert_self k s)).mul hR
        (ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk'))

end weighted_witt_matrix_condition

section Points

variable [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {ξ : local_measure_index W n}

def weighted_coordinate_sum_1 {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, ∑ j, ∑ j', (a (β, j) : ℝ) * number_field_zeta_condition.sum_100 σ n κ (β, j) (β, j') * a (β, j')

def frame_index_weight_1 {σ B : Type} (a : σ × Fin n → ℝ≥0) : (σ ⊕ B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun _ => 0) q.1

def extend_coordinate_weights {σ B : Type} (a : σ × Fin n → ℝ≥0) (t : ℝ≥0) : (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun _ => 0) (fun r => t * a (r.1, q.2)) q.1

def extend_coordinate_weights_1 {σ B : Type} [DecidableEq B] (a : σ × Fin n → ℝ≥0) (i : B) :
    (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun r => if r.2 = i then a (r.1, q.2) else 0) q.1

theorem xi_zero (aeval_smul_of_homogeneous_2 : local_residue_condition_1 ξ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix ρ A (witt_vector_ring p)) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω))
    (hw : IntegralDifferentialBasis w) :
    ξ Z w 0 = 0 := by
  have h0 : (0 : ρ × Fin n → ℝ≥0) = (0 : ℝ≥0) • (0 : ρ × Fin n → ℝ≥0) := (zero_smul _ _).symm
  calc ξ Z w 0 = ξ Z w ((0 : ℝ≥0) • 0) := congrArg (ξ Z w) h0
    _ = (0 : ℝ≥0) • ξ Z w 0 := aeval_smul_of_homogeneous_2 Z w 0 0 int_109 hw
    _ = 0 := zero_smul' _

theorem lifted_basis_weight_bound (hsub : local_prime_condition_1 ξ) {A ρ τ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [Fintype τ]
    (Z : A → characteristic_locus → ZMod (p ^ n)) {w w' : Matrix ρ A (witt_vector_ring p)} (e : τ ↪ ρ) {b : ρ × Fin n → ℝ≥0}
    (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (hw : IntegralDifferentialBasis w) (hw' : IntegralDifferentialBasis w')
    (hb : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (height_bihomogeneous_le : ∀ t, w (e t) = w' (e t)) : ξ Z w b = ξ Z w' b := by
  have eval2_smul_of_is_homogeneous : w.submatrix e id = w'.submatrix e id := Matrix.ext fun t l => congrFun (height_bihomogeneous_le t) l
  exact (hsub Z w e b int_109 hw hb).trans ((congrArg (fun M => ξ Z M _) eval2_smul_of_is_homogeneous).trans
      (hsub Z w' e b int_109 hw' hb).symm)

theorem residue_basis_estimate (h : SumUniformizationConditions ζ ξ) (hsub : local_prime_condition_1 ξ) {σ B : Type} [Fintype σ] [DecidableEq σ]
    [Fintype B]
    [DecidableEq B] (E : σ → characteristic_locus → ZMod (p ^ n)) (V : B → characteristic_locus → ZMod (p ^ n))
        (hE : siegel_uniformization_1 (fun ω α => E α ω))
    (h_le_6567 : siegel_uniformization_1 (fun ω α => Sum.elim E V α ω)) {d : σ → witt_vector_ring p} {g : B → witt_vector_ring p}
    (hd : ∀ β, IsUnit (d β))
    (hg : ∀ r, IsUnit (g r)) (a : σ × Fin n → ℝ≥0) :
    ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim d g)) (frame_index_weight_1 a) =
        ξ E (Matrix.diagonal d) a := by
  have con_105 : ∀ r, IsUnit (Sum.elim d g r) := fun r => by rcases r with β | r; exacts [hd β, hg r]
  refine (hsub (Sum.elim E V) _ (Function.Embedding.inl) _ h_le_6567 (lifted_basis_diagonal_of_units con_105)
      (fun q hq => by
    rcases q with ⟨β | r, j⟩
    · exact absurd ⟨β, rfl⟩ hq
    · rfl)).trans ?_
  set L : Matrix σ (σ ⊕ B) ℤ := Matrix.of fun β x => if x = Sum.inl β then 1 else 0
  have hLE : ∀ β ω, ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω = E β ω := by
    intro β ω
    simp [L]
  have hLU : siegel_uniformization_1 (fun ω β => ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω) := by
    simp only [hLE]; exact hE
  have positive_matrix_family_data := h.pull (Sum.elim E V) L (Matrix.diagonal d) a h_le_6567 hLU (lifted_basis_diagonal_of_units hd)
  simp only [hLE] at positive_matrix_family_data
  refine (Eq.trans ?_ positive_matrix_family_data.symm)
  congr 1
  refine Matrix.ext fun β x => ?_
  rcases x with β' | r
  · by_cases hβ : β = β' <;> simp [L, Matrix.diagonal_apply, hβ, Matrix.mul_apply]
  · simp [L, Matrix.diagonal_apply, Matrix.mul_apply]

theorem residue_quadratic_form_bound {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (c : ρ × Fin n → ℝ≥0) :
    ∑ x, ∑ y, (c x : ℝ) * number_field_zeta_condition.sum_100 ρ n κ x y * c y =
      ∑ r, ∑ j, ∑ j', (c (r, j) : ℝ) * number_field_zeta_condition.sum_100 ρ n κ (r, j) (r, j') * c (r, j') := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single r fun r' hr' =>
    Finset.sum_eq_zero fun j' _ => by simp [number_field_zeta_condition.sum_100, Ne.symm hr']]

theorem extended_weights_sum {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0)
    (N : ℕ) (t : ℝ≥0) :
    ∑ x, ∑ y, (extend_coordinate_weights (B := Fin N) a t x : ℝ) * number_field_zeta_condition.sum_100 (σ ⊕ σ × Fin N) n κ x y *
      extend_coordinate_weights (B := Fin N) a t y = (t : ℝ) ^ 2 * N * weighted_coordinate_sum_1 κ a := by
  rw [residue_quadratic_form_bound, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [extend_coordinate_weights, weighted_coordinate_sum_1, number_field_zeta_condition.sum_100, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [NeZero p] in
theorem diagonal_row_congr {ρ : Type} [DecidableEq ρ] {f f' : ρ → witt_vector_ring p} {r : ρ} (h : f r = f' r) :
    Matrix.diagonal f r = Matrix.diagonal f' r := by
  funext l
  simp only [Matrix.diagonal_apply, h]

theorem add_sq_le_twice_sum_sq (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

theorem constant_radius_family_estimate {κ : ℝ} (h : SumUniformizationConditions ζ ξ) (log_height_add_le_of_finrank_le : local_index_admissible ξ) (aeval_smul_of_homogeneous_2 : local_residue_condition_1 ξ)
    (hsub : local_prime_condition_1 ξ)
    (h_loc_3952 : local_measure_index_real_condition ξ κ) (hR : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0),
        modular_lifting_condition_2 ζ ξ b)
    (hS : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0), prime_field_condition_1 ζ ξ b)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    {u : σ → witt_vector_ring p}
    (hE : siegel_uniformization_1 (fun ω α => E α ω)) (hu : ∀ β, IsUnit (u β)) (N : ℕ) (hN : 0 < N) :
    dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 ≤ 4 * weighted_coordinate_sum_1 κ a / N := by
  classical
  obtain ⟨V, hV, -, -⟩ := h.scaled_box_comparison (B := σ × Fin N) E E hE hE
  set g : σ × Fin N → witt_vector_ring p := fun r => (((hu r.1).unit⁻¹ : (witt_vector_ring p)ˣ) : witt_vector_ring p) with h_arg_10410
  have hg : ∀ r, IsUnit (g r) := fun r => Units.isUnit _
  have hUf : IntegralDifferentialBasis (Matrix.diagonal (Sum.elim u g)) :=
    lifted_basis_diagonal_of_units fun r => by rcases r with β | r; exacts [hu β, hg r]
  have h1f : IntegralDifferentialBasis (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (witt_vector_ring p)) :=
      lifted_basis_of_is_unit_det (by simp)
  have h_mem_832 : ∀ i, ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (extend_coordinate_weights_1 a i) =
      ξ (Sum.elim E V) 1 (extend_coordinate_weights_1 a i) := by
    intro i
    have hk := weighted_diagonal_prod (b := extend_coordinate_weights_1 a i) h (hR _) Finset.univ
      (fun β => witt_unit_vector (Sum.inl β) (Sum.inr (β, i)) (hu β).unit)
      (fun β _ => weighted_diagonal_unit h (hR _) (hS _) Sum.inl_ne_inr (fun j => by simp [extend_coordinate_weights_1]) _)
    refine (lifted_basis_weight_bound hsub _ (Function.Embedding.sumMap (Function.Embedding.refl σ)
      (Function.Embedding.sectL σ i)) hV hUf (lifted_basis_of_is_unit_det hk.1) ?_ ?_).trans
      ((hk.2 _ hV).trans (h.base _ _ hV).symm)
    · rintro ⟨β | ⟨β, i'⟩, j⟩ hq
      · exact absurd ⟨Sum.inl β, rfl⟩ hq
      · by_cases hi : i' = i
        · subst hi; exact absurd ⟨Sum.inr β, rfl⟩ hq
        · simp [extend_coordinate_weights_1, hi]
    · rintro (β | β) <;> refine diagonal_row_congr ?_ <;>
        simp [witt_unit_vector, Finset.prod_ite_eq, h_arg_10410, Function.Embedding.sumMap]
  have szp_100 : ∀ s : Finset (Fin N), ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (∑ i ∈ s, extend_coordinate_weights_1 a i) =
      ξ (Sum.elim E V) 1 (∑ i ∈ s, extend_coordinate_weights_1 a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (xi_zero aeval_smul_of_homogeneous_2 _ _ hV hUf).trans (xi_zero aeval_smul_of_homogeneous_2 _ _ hV h1f).symm
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (log_height_add_le_of_finrank_le _ _ _ _ hV hUf).trans ((congrArg₂ (· ⊞₂ ·) (h_mem_832 i) ih).trans
          (log_height_add_le_of_finrank_le _ _ _ _ hV h1f).symm)
  have h_loc_21451 : ((N : ℝ≥0)⁻¹) • ∑ i : Fin N, extend_coordinate_weights_1 a i =
      frame_index_weight_1 a + extend_coordinate_weights (B := Fin N) a (N : ℝ≥0)⁻¹ := by
    funext q
    rcases q with ⟨β | ⟨β, i'⟩, j⟩
    · simp [extend_coordinate_weights_1, frame_index_weight_1, extend_coordinate_weights, Finset.sum_apply]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN.ne') _
    · simp [extend_coordinate_weights_1, frame_index_weight_1, extend_coordinate_weights, Finset.sum_apply]
  have heq : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (frame_index_weight_1 a + extend_coordinate_weights (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (frame_index_weight_1 a + extend_coordinate_weights (B := Fin N) a (N : ℝ≥0)⁻¹) := by
    rw [← h_loc_21451]
    exact (aeval_smul_of_homogeneous_2 _ _ _ _ hV hUf).trans ((congrArg _ (szp_100 Finset.univ)).trans
        (aeval_smul_of_homogeneous_2 _ _ _ _ hV h1f).symm)
  have height_bound_scaled_monomial : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (frame_index_weight_1 a) ⊞₂
        ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (extend_coordinate_weights (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (frame_index_weight_1 a) ⊞₂ ξ (Sum.elim E V) 1
          (extend_coordinate_weights (B := Fin N) a (N : ℝ≥0)⁻¹) :=
    (log_height_add_le_of_finrank_le _ _ _ _ hV hUf).symm.trans (heq.trans (log_height_add_le_of_finrank_le _ _ _ _ hV h1f))
  have hX := residue_basis_estimate h hsub E V hE hV hu hg a
  have h1 : (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (witt_vector_ring p)) =
      Matrix.diagonal (Sum.elim (fun _ : σ => (1 : witt_vector_ring p)) fun _ : σ × Fin N => 1) := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext r
    rcases r with β | r <;> rfl
  have hY : ξ (Sum.elim E V) 1 (frame_index_weight_1 a) = ζ E a :=
    (congrArg (fun M => ξ (Sum.elim E V) M (frame_index_weight_1 a)) h1).trans
      ((residue_basis_estimate h hsub E V hE hV (fun _ => isUnit_one) (fun _ => isUnit_one) a).trans
        (by rw [Matrix.diagonal_one]; exact h.base E a hE))
  have hm : ∀ w : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (witt_vector_ring p), IntegralDifferentialBasis w →
      isi_100 (ξ (Sum.elim E V) w (extend_coordinate_weights (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 =
              1 / N * weighted_coordinate_sum_1 κ a := by
    intro w hw
    rw [← ContinuousWeights.pairing_self_eq_norm_sq]
    refine (h_loc_3952 _ _ _ _ hV hw).trans ((extended_weights_sum κ a N _).trans ?_)
    have log_size_le : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    push_cast
    field_simp
  have hXY : dist (ξ E (Matrix.diagonal u) a) (ζ E a) ≤
      isi_100 (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
              (extend_coordinate_weights (B := Fin N) a (N : ℝ≥0)⁻¹)) +
        isi_100 (ξ (Sum.elim E V) 1 (extend_coordinate_weights (B := Fin N) a (N : ℝ≥0)⁻¹)) := by
    rw [← hX, ← hY]
    refine (dist_triangle _ (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (frame_index_weight_1 a) ⊞₂
      ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (extend_coordinate_weights (B := Fin N) a (N : ℝ≥0)⁻¹)) _).trans ?_
    rw [dist_add_right_1, height_bound_scaled_monomial, dist_comm, dist_add_right_1]
  calc dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2
      ≤ (isi_100 (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (extend_coordinate_weights (B := Fin N) a (N : ℝ≥0)⁻¹)) +
          isi_100 (ξ (Sum.elim E V) 1 (extend_coordinate_weights (B := Fin N) a (N : ℝ≥0)⁻¹))) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hXY 2
    _ ≤ 2 * (isi_100 (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
        (extend_coordinate_weights (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 +
          isi_100 (ξ (Sum.elim E V) 1 (extend_coordinate_weights (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2) :=
                  add_sq_le_twice_sum_sq _ _
    _ = 4 * weighted_coordinate_sum_1 κ a / N := by
      rw [hm _ hUf, hm _ h1f]
      ring

end Points

end residue_ring_matrix_bound

open residue_ring_matrix_bound in
theorem modular_matrix_bound_holds_1 : residue_ring_matrix_bound := by
  intro h_loc_4797 h_le_13 hSub h_loc_12706 h_le_3359 hTU hTS p _ _ W n ζ ξ κ hn hp2 hex h_loc_20120 hT σ _ _ E a u hE hu1
  obtain ⟨hAdd, h_loc_23907⟩ := h_le_13 h_loc_4797 p W n ζ ξ κ hn hp2 hex h_loc_20120 hT
  have key := fun (N : ℕ) (hN : 0 < N) =>
      constant_radius_family_estimate h_loc_20120 hAdd h_loc_23907 (hSub h_loc_4797 p W n ζ ξ κ hn hp2 hex h_loc_20120 hT)
    (h_loc_12706 h_loc_4797 p W n ζ ξ κ hn hp2 hex h_loc_20120 hT) 
    (fun b M hM Z w int_109 hw => h_le_3359 h_loc_4797 p W n ζ ξ κ hn hp2 hex h_loc_20120 hT M b hM.1 hM.2 Z w int_109 hw)
    (fun b x y c t hxy hl E' hle_121 => hTS h_loc_4797 h_le_3359 hTU p W n ζ ξ κ hn hp2 hex h_loc_20120 hT E' b x y c t
        hxy hle_121 hl)
    E a hE (fun β => is_unit_of_congr_one (hu1 β)) N hN
  refine eq_of_dist_eq_zero (le_antisymm (not_lt.1 fun hpos => ?_) dist_nonneg)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * weighted_coordinate_sum_1 κ a / dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2)
  have h1 := key (N + 1) N.succ_pos
  have has_deriv_at_linear_mul_difference : 0 < dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 := by positivity
  rw [div_lt_iff₀ has_deriv_at_linear_mul_difference] at hN
  rw [le_div_iff₀ (by positivity)] at h1
  push_cast at h1
  nlinarith

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
