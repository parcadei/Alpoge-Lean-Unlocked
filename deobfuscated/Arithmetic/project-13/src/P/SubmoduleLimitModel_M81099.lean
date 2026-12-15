module

public import P.WittTransformOfLinearIndependent_M01480
public import P.ExistsNormalizedGenericPoint_M39168

@[expose] public section

open scoped TensorProduct BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ValuedPolynomials_1
open Matrix
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def tensor_units_map (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : (P ⊗[K] A)ˣ →* (R ⊗[K] A)ˣ :=
  Units.map (push A φ : P ⊗[K] A →* R ⊗[K] A)

def const (R : Type) [CommRing R] [Algebra K R] : Aˣ →* (R ⊗[K] A)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight : A →ₐ[K] R ⊗[K] A) : A →* R ⊗[K] A)

@[simp] theorem push_unit_val (φ : P →ₐ[K] R) (z : (P ⊗[K] A)ˣ) : (tensor_units_map A φ z).1 = push A φ z.1 := rfl
@[simp] theorem coe_algebra_map_generated (a : Aˣ) : (const (K := K) R a).1 = (1 : R) ⊗ₜ a.1 := rfl

theorem FilteredValuationUnit.exists_norm_preserving_transport (hP : FilteredValuationUnit K P) {z z' : (P ⊗[K] A)ˣ} (h : ∀ φ : P →ₐ[K] K, tensor_units_map A φ z = tensor_units_map A φ z') : z = z' :=
  Units.ext (hP.ext fun φ => congrArg Units.val (h φ))

structure ExponentialOperatorSystem (K A : Type) [Field K] [Ring A] [Algebra K A] where
  N : ℕ
  U : ℕ → A
  e : K → Aˣ
  split_lie_quotient_add_2 : ∀ a b, e (a + b) = e a * e b
  eval_fderiv_eq_sum : ∀ a, (e a).1 = ∑ l ∈ Finset.range N, a ^ l • U l

namespace ExponentialOperatorSystem
variable (p : ExponentialOperatorSystem K A)

def exists_etale_chart_auxiliary (α : R) : R ⊗[K] A := ∑ l ∈ Finset.range p.N, (α ^ l) ⊗ₜ p.U l

theorem push_chart_auxiliary (φ : P →ₐ[K] R) (α : P) : push A φ (p.exists_etale_chart_auxiliary α) = p.exists_etale_chart_auxiliary (φ α) := by
  simp [exists_etale_chart_auxiliary, map_sum]

theorem chart_algebra_map (a : K) : (p.exists_etale_chart_auxiliary (algebraMap K R a) : R ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := by
  rw [p.eval_fderiv_eq_sum, TensorProduct.tmul_sum, exists_etale_chart_auxiliary]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.smul_tmul, ← map_pow, Algebra.algebraMap_eq_smul_one]

theorem chart_tensor_apply (a : K) : (p.exists_etale_chart_auxiliary a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.chart_algebra_map a

theorem etale_chart_zero : (p.exists_etale_chart_auxiliary (0 : R) : R ⊗[K] A) = 1 := by
  have h : p.e 0 = 1 := by simpa using p.split_lie_quotient_add_2 0 0
  have := p.chart_algebra_map (R := R) 0
  rwa [map_zero, h] at this

theorem chart_add [Infinite K] (a b : R) : (p.exists_etale_chart_auxiliary (a + b) : R ⊗[K] A) = p.exists_etale_chart_auxiliary a * p.exists_etale_chart_auxiliary b := by
  obtain ⟨φ, -, -, a', b', -, -, rfl, rfl⟩ := exists_generic_evaluation (K := K) 1 1 a b
  have : (p.exists_etale_chart_auxiliary (a' + b') : GeneralPosition_1 K ⊗[K] A) = p.exists_etale_chart_auxiliary a' * p.exists_etale_chart_auxiliary b' := algebraic_independence_affine_shift.ext fun ψ => by
    simp [push_chart_auxiliary, chart_tensor_apply, p.split_lie_quotient_add_2]
  simpa [push_chart_auxiliary] using congrArg (push A φ) this

def exists_adjoin_coeffs_of_valuation_cover [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.exists_etale_chart_auxiliary α, p.exists_etale_chart_auxiliary (-α), by rw [← chart_add, add_neg_cancel, etale_chart_zero], by rw [← chart_add, neg_add_cancel, etale_chart_zero]⟩

variable [Infinite K]
@[simp] theorem coordinate_dichotomy_fst (α : R) : (p.exists_adjoin_coeffs_of_valuation_cover α).1 = p.exists_etale_chart_auxiliary α := rfl
theorem is_unit_of_adic_congruence (a b : R) : p.exists_adjoin_coeffs_of_valuation_cover (a + b) = p.exists_adjoin_coeffs_of_valuation_cover a * p.exists_adjoin_coeffs_of_valuation_cover b := Units.ext (p.chart_add a b)
theorem map_coordinate (φ : P →ₐ[K] R) (α : P) : tensor_units_map A φ (p.exists_adjoin_coeffs_of_valuation_cover α) = p.exists_adjoin_coeffs_of_valuation_cover (φ α) := Units.ext (p.push_chart_auxiliary φ α)
theorem coordinate_algebra_map_1 (a : K) : p.exists_adjoin_coeffs_of_valuation_cover (algebraMap K R a) = const R (p.e a) := Units.ext (p.chart_algebra_map a)
theorem coordinate_map_eq_const (a : K) : p.exists_adjoin_coeffs_of_valuation_cover a = const K (p.e a) := p.coordinate_algebra_map_1 a
end ExponentialOperatorSystem

def weyl_word {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem distance_coefficient_eq_weyl_word {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) : exists_uniform_distance_coefficient u v t = weyl_word u v t := by
  simp [exists_uniform_distance_coefficient, weyl_word]

theorem special_linear_ext {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) : g = h :=
  Subtype.ext e
theorem coe_lower_unipotent (a : R) : (special_linear_element a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem coe_upper_unipotent (a : R) : (elementary_sl_matrix a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem diagonal_unit_coe (t : Rˣ) : (diagonal_unit t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

theorem special_linear_element_add (a b : R) : special_linear_element (a + b) = special_linear_element a * special_linear_element b := by
  apply special_linear_ext
  simp [coe_lower_unipotent]

theorem elementary_matrix_add (a b : R) : elementary_sl_matrix (a + b) = elementary_sl_matrix a * elementary_sl_matrix b := by
  apply special_linear_ext
  simp [coe_upper_unipotent, add_comm]

theorem map_special_linear_element (f : P →+* R) (a : P) : SpecialLinearGroup.map f (special_linear_element a) = special_linear_element (f a) := by
  apply special_linear_ext
  change (!![1, 0; a, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, 0; f a, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem map_elementary_sl_matrix (f : P →+* R) (a : P) : SpecialLinearGroup.map f (elementary_sl_matrix a) = elementary_sl_matrix (f a) := by
  apply special_linear_ext
  change (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, f a; 0, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem weyl_matrix_coe (t : Rˣ) : ((weyl_word special_linear_element elementary_sl_matrix t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
    !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  simp [weyl_word, coe_lower_unipotent, coe_upper_unipotent]

theorem weyl_mul_upper (t : Rˣ) (a : R) :
    weyl_word special_linear_element elementary_sl_matrix t * special_linear_element a = elementary_sl_matrix (-a * (t⁻¹ : Rˣ) ^ 2) * weyl_word special_linear_element elementary_sl_matrix t := by
  apply special_linear_ext
  simp [weyl_matrix_coe, coe_lower_unipotent, coe_upper_unipotent, pow_two, mul_assoc, mul_comm a]

theorem weyl_mul_lower_1 (t : Rˣ) (b : R) :
    weyl_word special_linear_element elementary_sl_matrix t * elementary_sl_matrix b = special_linear_element (-(t ^ 2 * b)) * weyl_word special_linear_element elementary_sl_matrix t := by
  apply special_linear_ext
  have : (t : R) ^ 2 * b * (t⁻¹ : Rˣ) = t * b := by
    rw [pow_two, mul_right_comm, Units.mul_inv_cancel_right]
  simp [weyl_matrix_coe, coe_lower_unipotent, coe_upper_unipotent, this]

theorem weyl_word_mul_inverse (t : Rˣ) : weyl_word special_linear_element elementary_sl_matrix t * (weyl_word special_linear_element elementary_sl_matrix 1)⁻¹ = diagonal_unit t := by
  rw [mul_inv_eq_iff_eq_mul]
  apply special_linear_ext
  simp [weyl_matrix_coe, diagonal_unit_coe]

theorem diagonal_unit_mul (s t : Rˣ) : diagonal_unit (s * t) = diagonal_unit s * diagonal_unit t := by
  apply special_linear_ext
  simp [diagonal_unit_coe, mul_comm]

structure SubmoduleLimitModel (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : ExponentialOperatorSystem K A
  v : ExponentialOperatorSystem K A
  left_action_eq : ∀ a, u.e a = ρ (special_linear_element a)
  right_action_eq : ∀ a, v.e a = ρ (elementary_sl_matrix a)

namespace SubmoduleLimitModel
variable [Infinite K] (r : SubmoduleLimitModel K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := weyl_word r.u.exists_adjoin_coeffs_of_valuation_cover r.v.exists_adjoin_coeffs_of_valuation_cover t

theorem map_torus_element (φ : P →ₐ[K] R) (t : Pˣ) : tensor_units_map A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, weyl_word, ExponentialOperatorSystem.map_coordinate]

theorem weyl_section_eq_const (t : Kˣ) : r.n₀ t = const K (r.ρ (weyl_word special_linear_element elementary_sl_matrix t)) := by
  simp only [n₀, weyl_word, ExponentialOperatorSystem.coordinate_map_eq_const, r.left_action_eq, r.right_action_eq, map_mul]

theorem reflection_mul_positive_root (t : Rˣ) (a : R) : r.n₀ t * r.u.exists_adjoin_coeffs_of_valuation_cover a = r.v.exists_adjoin_coeffs_of_valuation_cover (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t := by
  obtain ⟨φ, -, t', a', -, -, rfl, rfl, -⟩ := exists_generic_evaluation (K := K) 1 t a 0
  have : r.n₀ t' * r.u.exists_adjoin_coeffs_of_valuation_cover a' = r.v.exists_adjoin_coeffs_of_valuation_cover (-a' * (t'⁻¹ : (GeneralPosition_1 K)ˣ) ^ 2) * r.n₀ t' := algebraic_independence_affine_shift.exists_norm_preserving_transport fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (weyl_mul_upper (Units.map (ψ : GeneralPosition_1 K →* K) t') (ψ a'))
    simpa [map_torus_element, ExponentialOperatorSystem.map_coordinate, weyl_section_eq_const, ExponentialOperatorSystem.coordinate_map_eq_const, r.left_action_eq, r.right_action_eq] using this
  simpa [map_torus_element, ExponentialOperatorSystem.map_coordinate] using congrArg (tensor_units_map A φ) this

theorem reflection_mul_negative_root (t : Rˣ) (b : R) : r.n₀ t * r.v.exists_adjoin_coeffs_of_valuation_cover b = r.u.exists_adjoin_coeffs_of_valuation_cover (-(t ^ 2 * b)) * r.n₀ t := by
  obtain ⟨φ, -, t', b', -, -, rfl, rfl, -⟩ := exists_generic_evaluation (K := K) 1 t b 0
  have : r.n₀ t' * r.v.exists_adjoin_coeffs_of_valuation_cover b' = r.u.exists_adjoin_coeffs_of_valuation_cover (-(t' ^ 2 * b')) * r.n₀ t' := algebraic_independence_affine_shift.exists_norm_preserving_transport fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (weyl_mul_lower_1 (Units.map (ψ : GeneralPosition_1 K →* K) t') (ψ b'))
    simpa [map_torus_element, ExponentialOperatorSystem.map_coordinate, weyl_section_eq_const, ExponentialOperatorSystem.coordinate_map_eq_const, r.left_action_eq, r.right_action_eq] using this
  simpa [map_torus_element, ExponentialOperatorSystem.map_coordinate] using congrArg (tensor_units_map A φ) this

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem map_unit_class (φ : P →ₐ[K] R) (t : Pˣ) : tensor_units_map A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, map_torus_element]

theorem diagonal_section_eq_const (t : Kˣ) : r.h₀ t = const K (r.ρ (diagonal_unit t)) := by
  simp only [h₀, weyl_section_eq_const, ← weyl_word_mul_inverse, map_mul, map_inv]

theorem torus_element_mul (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t := by
  obtain ⟨φ, s', t', -, -, rfl, rfl, -, -⟩ := exists_generic_evaluation (K := K) s t 0 0
  have : r.h₀ (s' * t') = r.h₀ s' * r.h₀ t' := algebraic_independence_affine_shift.exists_norm_preserving_transport fun ψ => by
    simp [map_unit_class, diagonal_section_eq_const, diagonal_unit_mul]
  simpa [map_unit_class] using congrArg (tensor_units_map A φ) this

theorem torus_action_tensor_sum (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (diagonal_unit t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i := by
  obtain ⟨φ, -, t', -, -, -, rfl, -, -⟩ := exists_generic_evaluation (K := K) 1 t 0 0
  have hp : ∀ {S : Type} [CommRing S] [Algebra K S] (ψ : GeneralPosition_1 K →ₐ[K] S),
      push A ψ (∑ i ∈ I, ((t' ^ w i : (GeneralPosition_1 K)ˣ) : GeneralPosition_1 K) ⊗ₜ π i) =
        ∑ i ∈ I, ((Units.map (ψ : GeneralPosition_1 K →* S) t' ^ w i : Sˣ) : S) ⊗ₜ π i := by
    intro S _ _ ψ
    simp only [map_sum, push_tmul, ← map_zpow]
    rfl
  have : (r.h₀ t').1 = ∑ i ∈ I, ((t' ^ w i : (GeneralPosition_1 K)ˣ) : GeneralPosition_1 K) ⊗ₜ π i := algebraic_independence_affine_shift.ext fun ψ => by
    rw [hp, ← push_unit_val, map_unit_class, diagonal_section_eq_const, coe_algebra_map_generated, h, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.smul_tmul, Units.val_zpow_eq_zpow_val, smul_eq_mul, mul_one]
  rw [← hp, ← this, ← push_unit_val, map_unit_class]

theorem exists_extrema_of_bounded_zpow (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (special_linear_element a) = r.u.exists_adjoin_coeffs_of_valuation_cover a) ∧
      (∀ b, ϱ (elementary_sl_matrix b) = r.v.exists_adjoin_coeffs_of_valuation_cover b) ∧ (∀ t, ϱ (diagonal_unit t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ (t : F) (ht : t ≠ 0), exists_uniform_distance_coefficient r.u.exists_adjoin_coeffs_of_valuation_cover r.v.exists_adjoin_coeffs_of_valuation_cover t = r.n₀ (Units.mk0 t ht) := fun t ht =>
    distance_coefficient_eq_weyl_word r.u.exists_adjoin_coeffs_of_valuation_cover r.v.exists_adjoin_coeffs_of_valuation_cover (Units.mk0 t ht)
  have hw₁ : exists_uniform_distance_coefficient r.u.exists_adjoin_coeffs_of_valuation_cover r.v.exists_adjoin_coeffs_of_valuation_cover (1 : F) = r.n₀ 1 := distance_coefficient_eq_weyl_word r.u.exists_adjoin_coeffs_of_valuation_cover r.v.exists_adjoin_coeffs_of_valuation_cover (1 : Fˣ)
  obtain ⟨ϱ, hu, wed_100⟩ := rank_one_conjugation_relations (F := F) r.u.exists_adjoin_coeffs_of_valuation_cover r.v.exists_adjoin_coeffs_of_valuation_cover r.u.is_unit_of_adic_congruence r.v.is_unit_of_adic_congruence
    (fun t ht a => by rw [hw t ht, reflection_mul_positive_root]; simp [div_eq_mul_inv])
    (fun t ht b => by rw [hw t ht, reflection_mul_negative_root]; simp)
    (fun s hs t ht => by
      rw [hw s hs, hw t ht, hw _ (mul_ne_zero hs ht), hw₁, Units.mk0_mul]
      exact (r.torus_element_mul _ _).symm)
  refine ⟨ϱ, hu, wed_100, fun t => ?_, fun g => ?_⟩
  · simp only [← weyl_word_mul_inverse, h₀, n₀, weyl_word, map_mul, map_inv, hu, wed_100]
  · have := MonoidHom.eq_of_eqOn_dense (special_linear_generators_closure (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) (by
        rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · simp only [MonoidHom.comp_apply, map_special_linear_element, hu, ExponentialOperatorSystem.coordinate_algebra_map_1, r.left_action_eq]
        · simp only [MonoidHom.comp_apply, map_elementary_sl_matrix, wed_100, ExponentialOperatorSystem.coordinate_algebra_map_1, r.right_action_eq])
    exact DFunLike.congr_fun this g
end SubmoduleLimitModel
end Ari_102.PrimeLocalAnalysis.ValuedPolynomials_1
