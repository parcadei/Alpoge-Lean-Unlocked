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

theorem FilteredValuationUnit.exists_norm_preserving_transport (hP : FilteredValuationUnit K P) {z z' : (P ⊗[K] A)ˣ}
    (h : ∀ φ : P →ₐ[K] K, tensor_units_map A φ z = tensor_units_map A φ z') : z = z' :=
  Units.ext (hP.ext fun φ => by rw [← push_unit_val, ← push_unit_val, h φ])

private theorem transfer [Infinite K]
    (f g : ∀ (R : Type) [CommRing R] [Algebra K R], Rˣ → Rˣ → R → R → R ⊗[K] A)
    (hf : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : GeneralPosition_1 K →ₐ[K] R) s t a b,
      push A φ (f (GeneralPosition_1 K) s t a b) =
        f R (Units.map (φ : GeneralPosition_1 K →* R) s) (Units.map (φ : GeneralPosition_1 K →* R) t) (φ a) (φ b))
    (hg : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : GeneralPosition_1 K →ₐ[K] R) s t a b,
      push A φ (g (GeneralPosition_1 K) s t a b) =
        g R (Units.map (φ : GeneralPosition_1 K →* R) s) (Units.map (φ : GeneralPosition_1 K →* R) t) (φ a) (φ b))
    (hK : ∀ s t a b, f K s t a b = g K s t a b) (R : Type) [CommRing R] [Algebra K R]
    (s t : Rˣ) (a b : R) :
    f R s t a b = g R s t a b := by
  obtain ⟨φ, s', t', a', b', rfl, rfl, rfl, rfl⟩ := exists_generic_evaluation (K := K) s t a b
  rw [← hf, ← hg]
  exact congrArg _ (algebraic_independence_affine_shift.ext fun ψ => by rw [hf, hg, hK])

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
  rw [exists_etale_chart_auxiliary, p.eval_fderiv_eq_sum, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [← map_pow, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem chart_tensor_apply (a : K) : (p.exists_etale_chart_auxiliary a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.chart_algebra_map (R := K) a

private theorem aeval_sum_eq_zero_iff_coeff : p.e 0 = 1 := by simpa using p.split_lie_quotient_add_2 0 0

theorem etale_chart_zero : (p.exists_etale_chart_auxiliary (0 : R) : R ⊗[K] A) = 1 := by
  rw [← map_zero (algebraMap K R), chart_algebra_map, aeval_sum_eq_zero_iff_coeff]
  rfl

theorem chart_add [Infinite K] (a b : R) : (p.exists_etale_chart_auxiliary (a + b) : R ⊗[K] A) = p.exists_etale_chart_auxiliary a * p.exists_etale_chart_auxiliary b :=
  transfer (fun _ _ _ _ _ a b => p.exists_etale_chart_auxiliary (a + b)) (fun _ _ _ _ _ a b => p.exists_etale_chart_auxiliary a * p.exists_etale_chart_auxiliary b)
    (fun _ _ _ φ _ _ a b => by rw [push_chart_auxiliary, map_add])
    (fun _ _ _ φ _ _ a b => by rw [map_mul, push_chart_auxiliary, push_chart_auxiliary])
    (fun _ _ a b => by
      rw [chart_tensor_apply, chart_tensor_apply, chart_tensor_apply, p.split_lie_quotient_add_2, Units.val_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul])
    R 1 1 a b

def exists_adjoin_coeffs_of_valuation_cover [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.exists_etale_chart_auxiliary α, p.exists_etale_chart_auxiliary (-α), by rw [← p.chart_add, add_neg_cancel, p.etale_chart_zero],
    by rw [← p.chart_add, neg_add_cancel, p.etale_chart_zero]⟩

variable [Infinite K]
@[simp] theorem coordinate_dichotomy_fst (α : R) : (p.exists_adjoin_coeffs_of_valuation_cover α).1 = p.exists_etale_chart_auxiliary α := rfl
theorem is_unit_of_adic_congruence (a b : R) : p.exists_adjoin_coeffs_of_valuation_cover (a + b) = p.exists_adjoin_coeffs_of_valuation_cover a * p.exists_adjoin_coeffs_of_valuation_cover b := Units.ext (p.chart_add a b)
theorem map_coordinate (φ : P →ₐ[K] R) (α : P) : tensor_units_map A φ (p.exists_adjoin_coeffs_of_valuation_cover α) = p.exists_adjoin_coeffs_of_valuation_cover (φ α) :=
  Units.ext (by rw [push_unit_val, coordinate_dichotomy_fst, coordinate_dichotomy_fst, push_chart_auxiliary])
theorem coordinate_algebra_map_1 (a : K) : p.exists_adjoin_coeffs_of_valuation_cover (algebraMap K R a) = const R (p.e a) :=
  Units.ext (by rw [coordinate_dichotomy_fst, coe_algebra_map_generated, chart_algebra_map])
theorem coordinate_map_eq_const (a : K) : p.exists_adjoin_coeffs_of_valuation_cover a = const K (p.e a) :=
  Units.ext (by rw [coordinate_dichotomy_fst, coe_algebra_map_generated, chart_tensor_apply])
end ExponentialOperatorSystem

def weyl_word {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem distance_coefficient_eq_weyl_word {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) :
    exists_uniform_distance_coefficient u v t = weyl_word u v t := by
  simp [exists_uniform_distance_coefficient, weyl_word]

theorem special_linear_ext {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) :
    g = h := Subtype.ext e
theorem coe_lower_unipotent (a : R) : (special_linear_element a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem coe_upper_unipotent (a : R) : (elementary_sl_matrix a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem diagonal_unit_coe (t : Rˣ) :
    (diagonal_unit t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

private theorem two_by_two_mul_apply (g k : SpecialLinearGroup (Fin 2) R) (i j : Fin 2) :
    ((g * k : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i j =
      (g : Matrix (Fin 2) (Fin 2) R) i 0 * (k : Matrix (Fin 2) (Fin 2) R) 0 j +
        (g : Matrix (Fin 2) (Fin 2) R) i 1 * (k : Matrix (Fin 2) (Fin 2) R) 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem special_linear_element_add (a b : R) : special_linear_element (a + b) = special_linear_element a * special_linear_element b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_by_two_mul_apply, coe_lower_unipotent]

theorem elementary_matrix_add (a b : R) : elementary_sl_matrix (a + b) = elementary_sl_matrix a * elementary_sl_matrix b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_by_two_mul_apply, coe_upper_unipotent, add_comm]

theorem map_special_linear_element (f : P →+* R) (a : P) : SpecialLinearGroup.map f (special_linear_element a) = special_linear_element (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_lower_unipotent, SpecialLinearGroup.map_apply_coe]

theorem map_elementary_sl_matrix (f : P →+* R) (a : P) : SpecialLinearGroup.map f (elementary_sl_matrix a) = elementary_sl_matrix (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_upper_unipotent, SpecialLinearGroup.map_apply_coe]

theorem weyl_matrix_coe (t : Rˣ) :
    ((weyl_word special_linear_element elementary_sl_matrix t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weyl_word, two_by_two_mul_apply, coe_lower_unipotent, coe_upper_unipotent]

theorem weyl_mul_upper (t : Rˣ) (a : R) :
    weyl_word special_linear_element elementary_sl_matrix t * special_linear_element a = elementary_sl_matrix (-a * (t⁻¹ : Rˣ) ^ 2) * weyl_word special_linear_element elementary_sl_matrix t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_by_two_mul_apply, weyl_matrix_coe, coe_lower_unipotent, coe_upper_unipotent]
  linear_combination (-((t⁻¹ : Rˣ) * a)) * t.inv_mul

theorem weyl_mul_lower_1 (t : Rˣ) (b : R) :
    weyl_word special_linear_element elementary_sl_matrix t * elementary_sl_matrix b = special_linear_element (-(t ^ 2 * b)) * weyl_word special_linear_element elementary_sl_matrix t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_by_two_mul_apply, weyl_matrix_coe, coe_lower_unipotent, coe_upper_unipotent]
  linear_combination (-((t : R) * b)) * t.mul_inv

theorem weyl_word_mul_inverse (t : Rˣ) : weyl_word special_linear_element elementary_sl_matrix t * (weyl_word special_linear_element elementary_sl_matrix 1)⁻¹ = diagonal_unit t := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_by_two_mul_apply, weyl_matrix_coe, diagonal_unit_coe]

theorem diagonal_unit_mul (s t : Rˣ) : diagonal_unit (s * t) = diagonal_unit s * diagonal_unit t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_by_two_mul_apply, diagonal_unit_coe, mul_comm]

structure SubmoduleLimitModel (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : ExponentialOperatorSystem K A
  v : ExponentialOperatorSystem K A
  left_action_eq : ∀ a, u.e a = ρ (special_linear_element a)
  right_action_eq : ∀ a, v.e a = ρ (elementary_sl_matrix a)

namespace SubmoduleLimitModel
variable [Infinite K] (r : SubmoduleLimitModel K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := weyl_word r.u.exists_adjoin_coeffs_of_valuation_cover r.v.exists_adjoin_coeffs_of_valuation_cover t

theorem map_torus_element (φ : P →ₐ[K] R) (t : Pˣ) :
    tensor_units_map A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, weyl_word, ExponentialOperatorSystem.map_coordinate, Units.coe_map_inv]

theorem weyl_section_eq_const (t : Kˣ) : r.n₀ t = const K (r.ρ (weyl_word special_linear_element elementary_sl_matrix t)) := by
  simp only [n₀, weyl_word, ExponentialOperatorSystem.coordinate_map_eq_const, r.left_action_eq, r.right_action_eq, map_mul]

theorem reflection_mul_positive_root (t : Rˣ) (a : R) : r.n₀ t * r.u.exists_adjoin_coeffs_of_valuation_cover a = r.v.exists_adjoin_coeffs_of_valuation_cover (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t a _ => (r.n₀ t * r.u.exists_adjoin_coeffs_of_valuation_cover a).1)
    (fun R _ _ _ t a _ => (r.v.exists_adjoin_coeffs_of_valuation_cover (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t).1)
    (fun _ _ _ φ _ t a _ => by rw [← push_unit_val, map_mul, r.map_torus_element, r.u.map_coordinate])
    (fun _ _ _ φ _ t a _ => by
      rw [← push_unit_val, map_mul, r.map_torus_element, r.v.map_coordinate]
      simp)
    (fun _ t a _ => by
      rw [r.weyl_section_eq_const, r.u.coordinate_map_eq_const, r.v.coordinate_map_eq_const, r.left_action_eq, r.right_action_eq]
      simp only [← map_mul, weyl_mul_upper])
    R 1 t a 0

theorem reflection_mul_negative_root (t : Rˣ) (b : R) : r.n₀ t * r.v.exists_adjoin_coeffs_of_valuation_cover b = r.u.exists_adjoin_coeffs_of_valuation_cover (-(t ^ 2 * b)) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t b _ => (r.n₀ t * r.v.exists_adjoin_coeffs_of_valuation_cover b).1)
    (fun _ _ _ _ t b _ => (r.u.exists_adjoin_coeffs_of_valuation_cover (-(t ^ 2 * b)) * r.n₀ t).1)
    (fun _ _ _ φ _ t b _ => by rw [← push_unit_val, map_mul, r.map_torus_element, r.v.map_coordinate])
    (fun _ _ _ φ _ t b _ => by
      rw [← push_unit_val, map_mul, r.map_torus_element, r.u.map_coordinate]
      simp)
    (fun _ t b _ => by
      rw [r.weyl_section_eq_const, r.u.coordinate_map_eq_const, r.v.coordinate_map_eq_const, r.left_action_eq, r.right_action_eq]
      simp only [← map_mul, weyl_mul_lower_1])
    R 1 t b 0

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem map_unit_class (φ : P →ₐ[K] R) (t : Pˣ) :
    tensor_units_map A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, map_torus_element]

theorem diagonal_section_eq_const (t : Kˣ) : r.h₀ t = const K (r.ρ (diagonal_unit t)) := by
  simp only [h₀, weyl_section_eq_const, ← map_inv, ← map_mul, weyl_word_mul_inverse]

theorem torus_element_mul (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t :=
  Units.ext <| transfer (fun _ _ _ s t _ _ => (r.h₀ (s * t)).1)
    (fun _ _ _ s t _ _ => (r.h₀ s * r.h₀ t).1)
    (fun _ _ _ φ s t _ _ => by rw [← push_unit_val, r.map_unit_class, map_mul])
    (fun _ _ _ φ s t _ _ => by rw [← push_unit_val, map_mul, r.map_unit_class, r.map_unit_class])
    (fun s t _ _ => by rw [diagonal_section_eq_const, diagonal_section_eq_const, diagonal_section_eq_const, diagonal_unit_mul, map_mul, map_mul])
    R s t 0 0

theorem torus_action_tensor_sum (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (diagonal_unit t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i :=
  transfer (fun _ _ _ _ t _ _ => (r.h₀ t).1)
    (fun R _ _ _ t _ _ => ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i)
    (fun _ _ _ φ _ t _ _ => by rw [← push_unit_val, r.map_unit_class])
    (fun _ _ _ φ _ t _ _ => by
      simp only [map_sum, push_tmul, ← map_zpow, Units.coe_map, MonoidHom.coe_coe])
    (fun _ t _ _ => by
      rw [diagonal_section_eq_const, coe_algebra_map_generated, h t, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one, Units.val_zpow_eq_zpow_val])
    R 1 t 0 0

theorem exists_extrema_of_bounded_zpow (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (special_linear_element a) = r.u.exists_adjoin_coeffs_of_valuation_cover a) ∧
      (∀ b, ϱ (elementary_sl_matrix b) = r.v.exists_adjoin_coeffs_of_valuation_cover b) ∧ (∀ t, ϱ (diagonal_unit t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ t : Fˣ, exists_uniform_distance_coefficient r.u.exists_adjoin_coeffs_of_valuation_cover r.v.exists_adjoin_coeffs_of_valuation_cover (t : F) = r.n₀ t := fun t => distance_coefficient_eq_weyl_word _ _ t
  obtain ⟨ϱ, hl, hu⟩ := rank_one_conjugation_relations (F := F) r.u.exists_adjoin_coeffs_of_valuation_cover r.v.exists_adjoin_coeffs_of_valuation_cover r.u.is_unit_of_adic_congruence r.v.is_unit_of_adic_congruence
    (fun t ht a => by
      rw [← Units.val_mk0 ht, hw, r.reflection_mul_positive_root]
      simp [div_eq_mul_inv])
    (fun t ht b => by rw [← Units.val_mk0 ht, hw, r.reflection_mul_negative_root])
    (fun s hs t ht => by
      rw [← Units.val_mk0 hs, ← Units.val_mk0 ht, ← Units.val_one, ← Units.val_mul]
      simp only [hw]
      exact (r.torus_element_mul _ _).symm)
  have hd : ∀ t, ϱ (diagonal_unit t) = r.h₀ t := fun t => by
    simp [← weyl_word_mul_inverse, weyl_word, hl, hu, h₀, n₀]
  refine ⟨ϱ, hl, hu, hd, fun g => DFunLike.congr_fun
    (MonoidHom.eq_of_eqOn_dense (special_linear_generators_closure (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) ?_) g⟩
  rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
  · simp [map_special_linear_element, hl, r.u.coordinate_algebra_map_1, r.left_action_eq]
  · simp [map_elementary_sl_matrix, hu, r.v.coordinate_algebra_map_1, r.right_action_eq]
end SubmoduleLimitModel
end Ari_102.PrimeLocalAnalysis.ValuedPolynomials_1
