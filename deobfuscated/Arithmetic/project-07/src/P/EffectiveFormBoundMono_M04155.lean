module
public import P.AdmissibleMultiIndex_M34581
import P.CoefficientHeightMonomialLe_M28704

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field
open Fintype (card)

namespace arithmetic_mv_polynomial_condition_2

theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem add_two_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

theorem prime_window_dominates_doubling {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 2 * b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc 2 * b ≤ (b + 2) * (b + 2) := by nlinarith
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem fourfold_mul_le_growth {G : ℕ → ℕ} (hG : Num_100 G) {b p q r s : ℕ} (hp : p ≤ b) (hq : q ≤ b) (hr : r ≤ b)
    (hs : s ≤ b) : p * q * r * s ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  refine (show p * q * r * s ≤ b * b * b * b by gcongr).trans ?_
  rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases b <;> norm_num
  calc b * b * b * b ≤ (b + 2) ^ 4 := by
        rw [show (b + 2) ^ 4 = (b + 2) * (b + 2) * (b + 2) * (b + 2) by ring]
        gcongr <;> omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (prime_power_window_bounds_1 hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

theorem add_le_iterate_succ_of_le_iterate_2 {G : ℕ → ℕ} (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by omega) (prime_window_dominates_doubling hG (G^[i] b))

theorem iterate_le_lift_1 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (maj_100 hL.1 hi le_rfl).trans (hL.2 b)

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (ht : Exceptional_1 e t) :
    Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x :=
  exceptional_mono_1 h hx


theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  classical
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, support_monomial]
  simp only [one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem bounded_rename_of_le {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem bounded_pderiv_3 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (i : σ) :
    Bounded_1 (2 * g) (pderiv i P) := by
  refine ⟨(w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.total_degree_pderiv_le_of_le_succ P i).trans (hP.1.trans (by omega)), ?_⟩
  have h := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_pderiv_le P i
  change w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (pderiv i P) ≤ 2 ^ (2 * g)
  have h2 : w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height P ≤ 2 ^ g := hP.2
  calc w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (pderiv i P) ≤ P.totalDegree * w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height P := h
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) h2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

section Point
variable {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F)

theorem val_eq_hom_of_mem {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold w_arith.V.FieldValuedPoint.val
  simp [h]

theorem val_100 : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z (one_mem z.A)]
  exact map_one z.φ

theorem place_val_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z (zero_mem z.A)]
  exact map_zero z.φ

theorem residue_congr_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_hom_of_mem z (mul_mem hx hy), val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem place_val_linear_combination {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  have hs : (∑ i ∈ s, f i) = ((∑ i ∈ s, (⟨f i, hf i⟩ : z.A) : z.A) : K) := by
    rw [AddSubmonoidClass.coe_finsetSum]
  have hm : (∑ i ∈ s, f i) ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [val_eq_hom_of_mem z hm]
  simp_rw [val_eq_hom_of_mem z (hf _)]
  rw [← map_sum]
  congr 1
  exact Subtype.ext hs

theorem place_aeval {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  let h_loc_9225 : ι → z.A := fun i => ⟨w i, hw i⟩
  have hs : aeval w P = ((aeval h_loc_9225 P : z.A) : K) := by
    rw [← z.A.subtype_apply, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
    rfl
  have hm : aeval w P ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [val_eq_hom_of_mem z hm]
  have : (⟨aeval w P, hm⟩ : z.A) = aeval h_loc_9225 P := Subtype.ext hs
  rw [this, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
  congr 2
  funext i
  rw [RingHom.toIntAlgHom_apply, val_eq_hom_of_mem z (hw i)]

theorem det_mem_and_map_1 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (Matrix.of fun i j => z.val (M i j)).det := by
  let tensor_action_measure_and_linearity : Matrix ι ι z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hs : M.det = ((tensor_action_measure_and_linearity.det : z.A) : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  have hm : M.det ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [val_eq_hom_of_mem z hm]
  have : (⟨M.det, hm⟩ : z.A) = tensor_action_measure_and_linearity.det := Subtype.ext hs
  rw [this, RingHom.map_det]
  congr 1
  ext i j
  simp [tensor_action_measure_and_linearity, val_eq_hom_of_mem z (hM i j)]

theorem map_inv_of_mem {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by rw [← residue_congr_mul z hy hy', mul_inv_cancel₀ h0, val_100]
  exact ⟨left_ne_zero_of_mul_eq_one h1, (eq_inv_of_mul_eq_one_right h1)⟩

end Point

theorem derivation_mv_polynomial_aeval {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, hX, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem log_height_coordinate_le {F : Type} [Field F] [NumberField F] {M : ℕ} (X : Fin (M + 1) → F) (h0 : X 0 = 1)
    (m : Fin (M + 1)) : logHeight₁ (X m) ≤ logHeight X := by
  rw [logHeight₁_eq_logHeight]
  have : ![X m, 1] = X ∘ ![m, 0] := by
    funext i
    fin_cases i <;> simp [h0]
  rw [this]
  exact logHeight_comp_le _ _

theorem log_height_eq_finrank_mul_height_1 {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * ht x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem one_le_one_add_log_abs_discr_2 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

def exists_realization_with_prescribed_basis {n : ℕ} {ν : Type} (p : ν) : Option (Fin n) → Fin n ⊕ ν := fun o => o.elim (Sum.inr p) Sum.inl

theorem injective_coordinate_index {n : ℕ} {ν : Type} (p : ν) : Function.Injective (exists_realization_with_prescribed_basis (n := n) p) := by
  intro a b h
  cases a <;> cases b <;> simp_all [exists_realization_with_prescribed_basis]

theorem rename_right_vanishes {n : ℕ} {ν : Type} [DecidableEq ν] {p q : ν} (h : q ≠ p)
    (Q : MvPolynomial (Option (Fin n)) ℤ) : pderiv (Sum.inr q) (rename (exists_realization_with_prescribed_basis p) Q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hq => ?_
  obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hq)
  cases o <;> simp_all [exists_realization_with_prescribed_basis]

theorem derivation_polynomial_relations {K F : Type} [Field K] [CharZero K] [Field F] {n : ℕ} {ν : Type} [Fintype ν]
    [DecidableEq ν] (aev_100 : Fin n → Derivation ℚ K K) (ξ : Fin n ⊕ ν → K) (ρ : ν → MvPolynomial (Fin n ⊕ ν) ℤ)
    (hρ : ∀ i, aeval ξ (ρ i) = 0) (h_loc_16134 : ∀ s t, aev_100 s (ξ (Sum.inl t)) = if t = s then 1 else 0)
    (z : w_arith.V.FieldValuedPoint K F) (hξ : ∀ l, ξ l ∈ z.A) (has_deriv_at_radial_eval : ∀ s l, aev_100 s (ξ l) ∈ z.A)
    (h_loc_2086 : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (ρ i))).det ≠ 0) :
    Tangent_1 ρ (fun l => z.val (ξ l)) fun s l => z.val (aev_100 s (ξ l)) := by
  refine ⟨fun i => ?_, h_loc_2086, fun s t => ?_, fun s i => ?_⟩
  · rw [← (place_aeval z ξ hξ (ρ i)).2, hρ i, place_val_zero]
  · show z.val (aev_100 s (ξ (Sum.inl t))) = _
    rw [h_loc_16134 s t]
    by_cases h : s = t
    · subst h; simp [val_100]
    · simp [Ne.symm h, h, place_val_zero]
  · have hp : ∀ l, aeval ξ (pderiv l (ρ i)) ∈ z.A := fun l => (place_aeval z ξ hξ _).1
    have hm : ∀ l, aeval ξ (pderiv l (ρ i)) * aev_100 s (ξ l) ∈ z.A := fun l => mul_mem (hp l) (has_deriv_at_radial_eval s l)
    have key := place_val_linear_combination z Finset.univ _ hm
    rw [← derivation_mv_polynomial_aeval, hρ i, map_zero, place_val_zero] at key
    rw [key.2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [residue_congr_mul z (hp l) (has_deriv_at_radial_eval s l), (place_aeval z ξ hξ _).2, mul_comm]

theorem valuation_estimate_of_polynomial_relations {K F : Type} [Field K] [Field F] {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (ξ : Fin n ⊕ ν → K) (Q : ν → MvPolynomial (Option (Fin n)) ℤ) (z : w_arith.V.FieldValuedPoint K F) (hξ : ∀ l, ξ l ∈ z.A)
    (hQ : ∀ p, z.val (aeval (ξ ∘ exists_realization_with_prescribed_basis p) (pderiv none (Q p))) ≠ 0) :
    (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (exists_realization_with_prescribed_basis i) (Q i)))).det ≠ 0 := by
  have hdiag : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (exists_realization_with_prescribed_basis i) (Q i)))) =
      Matrix.diagonal fun p => z.val (aeval (ξ ∘ exists_realization_with_prescribed_basis p) (pderiv none (Q p))) := by
    ext i j
    by_cases h : i = j
    · subst h
      have he : (Sum.inr i : Fin n ⊕ ν) = exists_realization_with_prescribed_basis i none := rfl
      rw [Matrix.of_apply, Matrix.diagonal_apply_eq, he, pderiv_rename (injective_coordinate_index i), aeval_rename,
        (place_aeval z (ξ ∘ exists_realization_with_prescribed_basis i) (fun o => hξ _) _).2]
      rfl
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ h, rename_right_vanishes (Ne.symm h), map_zero]
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => hQ p

theorem mul_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) {b p q : ℕ} (hp : p ≤ b + 2) (hq : q ≤ b + 2) : p * q ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc p * q ≤ (b + 2) * (b + 2) := Nat.mul_le_mul hp hq
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem valuation_point_coordinate_bound {K F ι : Type} [Field K] [CharZero K] [Field F] {n : ℕ} (aev_100 : Fin n → Derivation ℚ K K) (ξ : ι → K)
    (z : w_arith.V.FieldValuedPoint K F) (I : Fin n → ι) (h0 : ∀ t, ξ (I t) ≠ 0) (hA : ∀ t, ξ (I t) ∈ z.A)
    (hinv : ∀ t, (ξ (I t))⁻¹ ∈ z.A) (has_deriv_at_radial_eval : ∀ s t, aev_100 s (ξ (I t)) ∈ z.A) :
    (Matrix.of fun i j => aev_100 j (ξ (I i)) / ξ (I i)).det ∈ z.A ∧
      coordinate_minor (fun l => z.val (ξ l)) (fun s l => z.val (aev_100 s (ξ l))) I =
        z.val (Matrix.of fun i j => aev_100 j (ξ (I i)) / ξ (I i)).det := by
  have hM : ∀ i j, (Matrix.of fun i j => aev_100 j (ξ (I i)) / ξ (I i)) i j ∈ z.A := fun i j => by
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact mul_mem (has_deriv_at_radial_eval j i) (hinv i)
  refine ⟨(det_mem_and_map_1 z _ hM).1, ?_⟩
  rw [(det_mem_and_map_1 z _ hM).2, coordinate_minor, ← Matrix.det_transpose]
  congr 1
  ext s t
  simp only [Matrix.transpose_apply, Matrix.of_apply, div_eq_mul_inv]
  rw [residue_congr_mul z (has_deriv_at_radial_eval t s) (hinv s), (map_inv_of_mem z (hA s) (hinv s) (h0 s)).2]

theorem exists_bounded_height_polynomial_data {F ι : Type} [Field F] [NumberField F] [Fintype ι] {M : ℕ} (x : ι → F)
    (X : Fin (M + 1) → F) (h_loc_24386 : X 0 = 1) (c g g₀ : ℕ) (hx : ∀ l, ht (x l) ≤ c * (1 + ∑ m, ht (X m)))
    (hc : (g + 1) * card ι * c * (M + 1) ≤ g₀ + 1) :
    (1 / (g₀ + 1) : ℝ) * ∑ l, logHeight₁ (x l) ≤ (1 / (g + 1) : ℝ) * logHeight X + (finrank ℚ F : ℝ) := by
  set d : ℝ := (finrank ℚ F : ℝ)
  set H : ℝ := logHeight X
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hH : 0 ≤ H := logHeight_nonneg X
  have hX : ∑ m, ht (X m) ≤ (M + 1) * (H / d) := by
    have : ∀ m, ht (X m) ≤ H / d := fun m => by
      rw [ht]
      exact div_le_div_of_nonneg_right (log_height_coordinate_le X h_loc_24386 m) hd.le
    calc ∑ m, ht (X m) ≤ ∑ _m : Fin (M + 1), H / d := Finset.sum_le_sum fun m _ => this m
      _ = (M + 1) * (H / d) := by simp
  have hl : ∀ l, logHeight₁ (x l) ≤ c * d + c * (M + 1) * H := fun l => by
    rw [log_height_eq_finrank_mul_height_1]
    have h1 := hx l
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    calc d * ht (x l) ≤ d * (c * (1 + (M + 1) * (H / d))) := by gcongr; exact h1.trans (by gcongr)
      _ = c * d + c * (M + 1) * H := by field_simp
  have hsum : ∑ l, logHeight₁ (x l) ≤ card ι * (c * d + c * (M + 1) * H) := by
    calc ∑ l, logHeight₁ (x l) ≤ ∑ _l : ι, (c * d + c * (M + 1) * H) := Finset.sum_le_sum fun l _ => hl l
      _ = card ι * (c * d + c * (M + 1) * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcR : ((g : ℝ) + 1) * card ι * c * (M + 1) ≤ g₀ + 1 := by exact_mod_cast hc
  have hA : (card ι : ℝ) * c ≤ g₀ + 1 := by
    refine le_trans ?_ hcR
    have h0 : (0 : ℝ) ≤ card ι * c := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (g + 1) * (M + 1) by nlinarith) h0]
  have hpos : (0 : ℝ) < g₀ + 1 := by positivity
  rw [one_div, inv_mul_le_iff₀ hpos]
  refine hsum.trans ?_
  have hg : (0 : ℝ) < g + 1 := by positivity
  have e1 : (card ι : ℝ) * (c * d) ≤ (g₀ + 1) * d := by nlinarith
  have e2 : (card ι : ℝ) * (c * (M + 1) * H) ≤ (g₀ + 1) * (1 / (g + 1) * H) := by
    rw [← mul_assoc, one_div, ← div_eq_inv_mul, mul_div_assoc']
    rw [le_div_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_right hcR hH]
  nlinarith

end arithmetic_mv_polynomial_condition_2

open arithmetic_mv_polynomial_condition_2 in
theorem radial_polynomial_lifting : lift_radial_polynomial_bound := by
  intro G G' h_le_5658 hL hR hF g P T B _ u h_loc_24806 h_loc_6143 hB hu blo_104
  classical
  obtain ⟨h_arg_5863, h_loc_12541, -, -, -, -, h_loc_22093, h_loc_1631, -⟩ := hL
  have hG : Num_100 G := h_le_5658.1
  let E : FinitelyIndexedField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_loc_24806.2.1 }
  have hx : ∀ b, Alg_102 g E.y (P.x b) := h_loc_24806.2.2.1
  have hT : Function.Injective T := h_loc_24806.2.1.injective.of_comp
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T hT
    have h2 := h_loc_24806.1
    simp only [Fintype.card_fin] at h1
    omega
  have hM : P.M ≤ g := by have := h_loc_24806.1; omega
  have hg2 : g + 2 ≤ G g := add_two_le_window hG g
  have h_le_4488 : G g + 2 ≤ G (G g) := add_two_le_window hG (G g)
  have h_le_3966 : G (G g) + 2 ≤ G (G (G g)) := add_two_le_window hG (G (G g))
  have h_le_3194 : G (G (G g)) + 2 ≤ G (G (G (G g))) := add_two_le_window hG (G (G (G g)))
  have h_subset_95 : ∀ β i, Alg_102 (G g) E.y (u β i) := fun β i =>
    (h_loc_12541 E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 =>
    blo_104 β (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  choose Q hQb h_ne_zero_368 h_loc_3705 using fun p : B × Fin P.n => h_loc_22093 E (G g) (u p.1 p.2) (h_subset_95 p.1 p.2)
  let ξ : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t => P.x (T t)) fun p => u p.1 p.2
  have h_loc_22751 : ∀ p, ξ ∘ exists_realization_with_prescribed_basis p = fun o : Option (Fin P.n) => o.elim (u p.1 p.2) E.y := fun p => by
    funext o
    cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p => rename (exists_realization_with_prescribed_basis p) (Q p)
  have hρ : ∀ p, aeval ξ (ρ p) = 0 := fun p => by
    simp only [ρ, aeval_rename, h_loc_22751]
    exact h_ne_zero_368 p
  have hN : card (Fin P.n ⊕ B × Fin P.n) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc P.n + card B * P.n = P.n * (1 + card B) := by ring
      _ ≤ G g := mul_le_prime_power_window hG (by omega) (by omega)
  have hN' : card B * P.n ≤ G g := by
    have h := hN
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have h_loc_3362 : ∀ l, Alg_102 (G g) E.y (ξ l) := by
    rintro (t | p)
    · exact alg_111 (prime_power_window_bounds_1 hG g) (hx (T t))
    · exact h_subset_95 p.1 p.2
  obtain ⟨h_arg_12406, h_arg_9556, h_loc_19600⟩ := hR E (G g) (Fin (P.M + 1)) P.x (Finset.univ.image ξ)
    ⟨show card (Fin P.n) ≤ G g by simp only [Fintype.card_fin]; omega, show card (Fin (P.M + 1)) ≤ G g by simp only [Fintype.card_fin]; omega,
      fun l => alg_111 (prime_power_window_bounds_1 hG g) (hx l)⟩
    ⟨Finset.card_image_le.trans (by simpa using hN), fun f hf => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hf
      exact h_loc_3362 l⟩
    (fun f _ => by
      rw [show gen P.x = ⊤ from P.integral_comparison_eq]
      exact IntermediateField.mem_top)

  have period_coordinates_2 : ∀ {k : ℕ} {f : P.K}, k ≤ 99 → Alg_102 (G^[k] g) E.y f → Alg_102 (G' g) E.y f :=
    fun hk hf => alg_111 (iterate_le_lift_1 h_le_5658 hk g) hf
  have hInv : ∀ {k : ℕ} {f : P.K}, Alg_102 k E.y f → Alg_102 (G k) E.y f⁻¹ :=
    fun hf => (h_arg_5863 E _ _ _ hf hf).2.2.2.1
  have h_loc_4808 : ∀ s (p : B × Fin P.n), Alg_102 (G (G (G g))) E.y (P.aev_100 s (u p.1 p.2)) := by
    intro s p
    have hc : ∀ m : ℤ, m.natAbs ≤ 1 → Alg_102 (G (G g)) E.y (m : P.K) := fun m hm =>
      (h_arg_5863 E _ _ _ (h_subset_95 p.1 p.2) (h_subset_95 p.1 p.2)).2.2.2.2.2 m (hm.trans (Nat.one_le_two_pow))
    refine h_loc_1631 E (G (G g)) (P.aev_100 s) (u p.1 p.2) ⟨show card (Fin P.n) ≤ G (G g) by
      simp only [Fintype.card_fin]; omega, show card (Fin P.n) ≤ G (G g) by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩ (alg_111 (prime_power_window_bounds_1 hG _) (h_subset_95 p.1 p.2))
    show Alg_102 (G (G g)) E.y (P.aev_100 s (P.x (T l)))
    rw [h_loc_6143 l s]
    split_ifs
    · simpa using hc 1 (by norm_num)
    · simpa using hc 0 (by norm_num)
  have h_exists_166 : ∀ β, Alg_102 (G^[6] g) E.y (P.der_117 (u β))⁻¹ := by
    intro β
    have h_loc_576 : ∀ i j, Alg_102 (G (G (G (G g)))) E.y (P.aev_100 j (u β i) / u β i) := fun i j => by
      rw [div_eq_mul_inv]
      exact (h_arg_5863 E _ _ _ (h_loc_4808 j (β, i))
        (alg_111 (prime_power_window_bounds_1 hG _) (hInv (h_subset_95 β i)))).2.1
    have dif_105 := (h_loc_12541 E (G (G (G (G g)))) (Fin P.n)).2 (Matrix.of fun i j => P.aev_100 j (u β i) / u β i)
      (by simp only [Fintype.card_fin]; omega) h_loc_576
    exact hInv dif_105
  have h_lt_508 : ∀ p : B × Fin P.n, Alg_102 (G^[5] g) E.y (aeval (ξ ∘ exists_realization_with_prescribed_basis p) (pderiv none (Q p)))⁻¹ := by
    intro p
    refine hInv ((h_loc_12541 E (G (G (G g))) (Option (Fin P.n))).1 (ξ ∘ exists_realization_with_prescribed_basis p) _ (fun o => ?_)
      ⟨pderiv none (Q p), 1, effective_form_bound_mono (prime_window_dominates_doubling hG _) (bounded_pderiv_3 (hQb p) none),
        bounded_of_variable_or_constant _, by simp, by simp⟩)
    rw [h_loc_22751]
    cases o with
    | none => exact alg_111 ((prime_power_window_bounds_1 hG _).trans (prime_power_window_bounds_1 hG _)) (h_subset_95 p.1 p.2)
    | some t => exact alg_111 (maj_100 hG (Nat.zero_le 3) le_rfl) (hx (T t))
  let indexed_polynomial_row := Finset.univ.image fun p : B × Fin P.n => (u p.1 p.2)⁻¹
  let finitary_prime_condition := Finset.univ.image fun q : Fin P.n × (B × Fin P.n) => P.aev_100 q.1 (u q.2.1 q.2.2)
  let integral_polynomial_hypothesis := Finset.univ.image fun β => (P.der_117 (u β))⁻¹
  let E6 := Finset.univ.image fun p : B × Fin P.n => (aeval (ξ ∘ exists_realization_with_prescribed_basis p) (pderiv none (Q p)))⁻¹
  refine ⟨h_arg_12406 ∪ Finset.univ.image ξ ∪ indexed_polynomial_row ∪ finitary_prime_condition ∪ integral_polynomial_hypothesis ∪ E6, ⟨?_, ?_⟩, ?_⟩
  · have c1 := h_arg_9556.1
    have c2 : (Finset.univ.image ξ).card ≤ G g := Finset.card_image_le.trans (by simpa using hN)
    have curve_point_vanishing_of_fiber_hypotheses : indexed_polynomial_row.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have integer_ring_criterion_of_saturation : finitary_prime_condition.card ≤ G (G g) := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact mul_le_prime_power_window hG (by omega) (by omega))
    have curve_point_bound_of_auxiliary_bounds : integral_polynomial_hypothesis.card ≤ g := Finset.card_image_le.trans (by simpa using hB)
    have valuation_extension_of_approximation : E6.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have hsum : (h_arg_12406 ∪ Finset.univ.image ξ ∪ indexed_polynomial_row ∪ finitary_prime_condition ∪ integral_polynomial_hypothesis ∪ E6).card ≤
        h_arg_12406.card + (Finset.univ.image ξ).card + indexed_polynomial_row.card + finitary_prime_condition.card + integral_polynomial_hypothesis.card + E6.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    have abv_100 : 6 * G (G g) ≤ G (G (G g)) := mul_le_prime_power_window hG (by omega) (by omega)
    have hfin : G (G (G g)) ≤ G' g := iterate_le_lift_1 h_le_5658 (by norm_num : 3 ≤ 99) g
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, indexed_polynomial_row, finitary_prime_condition, integral_polynomial_hypothesis, E6] at hf
    rcases hf with ((((hf | ⟨l, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨β, rfl⟩) | ⟨p, rfl⟩
    · exact period_coordinates_2 (k := 2) (by norm_num) (h_arg_9556.2 f hf)
    · exact period_coordinates_2 (k := 1) (by norm_num) (h_loc_3362 l)
    · exact period_coordinates_2 (k := 2) (by norm_num) (hInv (h_subset_95 p.1 p.2))
    · exact period_coordinates_2 (k := 3) (by norm_num) (h_loc_4808 q.1 q.2)
    · exact period_coordinates_2 (by norm_num) (h_exists_166 β)
    · exact period_coordinates_2 (by norm_num) (h_lt_508 p)

  intro F _ _ z hz
  have hmem : ∀ f, (f ∈ h_arg_12406 ∨ f ∈ Finset.univ.image ξ ∨ f ∈ indexed_polynomial_row ∨ f ∈ finitary_prime_condition ∨ f ∈ integral_polynomial_hypothesis ∨ f ∈ E6) → f ∈ z.A := by
    intro f hf
    apply hz
    simp only [Finset.mem_union]
    tauto
  have h_mem_2277 : ∀ l, ξ l ∈ z.A := fun l =>
    hmem _ (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have h_loc_24839 : ∀ p : B × Fin P.n, (u p.1 p.2)⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
  have h_mem_2486 : ∀ s l, P.aev_100 s (ξ l) ∈ z.A := by
    rintro s (t | p)
    · show P.aev_100 s (P.x (T t)) ∈ z.A
      rw [h_loc_6143 t s]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (s, p)))))))
  have h_inj_43 : ∀ β, (P.der_117 (u β))⁻¹ ∈ z.A := fun β =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have h_le_4957 : ∀ p, (aeval (ξ ∘ exists_realization_with_prescribed_basis p) (pderiv none (Q p)))⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))))
  have h_loc_18077 : ∀ p, z.val (aeval (ξ ∘ exists_realization_with_prescribed_basis p) (pderiv none (Q p))) ≠ 0 := fun p =>
    (map_inv_of_mem z (place_aeval z (ξ ∘ exists_realization_with_prescribed_basis p) (fun o => h_mem_2277 _) _).1 (h_le_4957 p) (by rw [h_loc_22751]; exact h_loc_3705 p)).1
  have htan := derivation_polynomial_relations (fun s => P.aev_100 s) ξ ρ hρ (fun s t => h_loc_6143 t s) z h_mem_2277 h_mem_2486
    (valuation_estimate_of_polynomial_relations ξ Q z h_mem_2277 h_loc_18077)
  have noe_100 : ∀ p, Bounded_1 (G (G (G g))) (ρ p) := fun p =>
    bounded_rename_of_le (injective_coordinate_index p) (effective_form_bound_mono (prime_power_window_bounds_1 hG _) (hQb p))
  rcases hF (G (G (G g))) (Fin P.n) (B × Fin P.n) ρ (by omega) noe_100 F _ _ htan with hex | hineq
  · exact Or.inl (exceptional_mono_1 (iterate_le_lift_1 h_le_5658 (by norm_num : 4 ≤ 99) g) hex)
  right
  intro a b
  let I : B → Fin P.n → Fin P.n ⊕ B × Fin P.n := fun β t => Sum.inr (β, t)
  have hfr : ∀ β, (P.der_117 (u β)) ∈ z.A ∧ coordinate_minor (fun l => z.val (ξ l))
      (fun s l => z.val (P.aev_100 s (ξ l))) (I β) = z.val (P.der_117 (u β)) := fun β =>
    valuation_point_coordinate_bound (fun s => P.aev_100 s) ξ z (I β) (fun t => hu0 β t) (fun t => h_mem_2277 _) (fun t => h_loc_24839 (β, t))
      (fun s t => h_mem_2486 s _)
  have eva_108 : ∀ β, coordinate_minor (fun l => z.val (ξ l)) (fun s l => z.val (P.aev_100 s (ξ l))) (I β) ≠ 0 := fun β => by
    rw [(hfr β).2]
    exact (map_inv_of_mem z (hfr β).1 (h_inj_43 β) (blo_104 β)).1
  have key := hineq (I ∘ a) (I ∘ b) (fun w => eva_108 (a w)) (fun w => eva_108 (b w))
  have heq : adelic_height (fun β => z.val (P.der_117 (u β))) (fun β i => z.val (u β i)) a b =
      adelic_height (coordinate_minor (fun l => z.val (ξ l)) (fun s l => z.val (P.aev_100 s (ξ l))))
        (fun J s => z.val (ξ (J s))) (I ∘ a) (I ∘ b) := by
    have : (fun β => z.val (P.der_117 (u β))) =
        fun β => coordinate_minor (fun l => z.val (ξ l)) (fun s l => z.val (P.aev_100 s (ξ l))) (I β) :=
      funext fun β => ((hfr β).2).symm
    rw [this]
    rfl
  rw [heq]
  refine key.trans ?_
  have hc : (g + 1) * card (Fin P.n ⊕ B × Fin P.n) * G (G g) * (P.M + 1) ≤ G (G (G g)) + 1 :=
    (fourfold_mul_le_growth hG (by omega) (by omega) le_rfl (by omega)).trans (Nat.le_succ _)
  have hhx := exists_bounded_height_polynomial_data (fun l => z.val (ξ l)) (fun i => z.val (P.x i))
    (by simp only [P.x_zero, val_100]) (G (G g)) g (G (G (G g)))
    (fun l => h_loc_19600 F z (fun f hf => hmem f (Or.inl hf)) (ξ l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hc
  set d := finrank ℚ F
  have h_loc_4785 : d + G (G (G (G g)) + d) ≤ G' (g + d) := by
    have h1 : G (G (G g)) ≤ G^[3] (g + d) := maj_100 hG (le_refl 3) (Nat.le_add_right g d)
    have h2 : d ≤ G^[3] (g + d) := maj_100 hG (Nat.zero_le 3) (Nat.le_add_left d g)
    have h3 : G (G (G (G g)) + d) ≤ G^[5] (g + d) := by
      rw [Function.iterate_succ_apply']
      exact hG.1 (add_le_iterate_succ_of_le_iterate_2 hG h1 h2)
    have h4 : d ≤ G^[5] (g + d) := maj_100 hG (Nat.zero_le 5) (Nat.le_add_left d g)
    exact (add_le_iterate_succ_of_le_iterate_2 hG h4 h3).trans (iterate_le_lift_1 h_le_5658 (by norm_num) _)
  have h_loc_17400 : (d : ℝ) + G (G (G (G g)) + d) ≤ G' (g + d) := by exact_mod_cast h_loc_4785
  have coefficient_norm_4 := one_le_one_add_log_abs_discr_2 F
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  simp only [faltings_coset_bound]
  nlinarith

end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
