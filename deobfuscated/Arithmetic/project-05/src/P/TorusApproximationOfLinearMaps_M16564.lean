import P.ExistsUpperTriangularFactor_M87690
import P.InvariantPairApproximation_M50620
import P.FiberCountRigidity_M19377

namespace NumberFieldEmbeddings_1

open Matrix Finset

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem scaled_matrix_sub_one_pos_semidef {A : Matrix κ κ ℝ} (hA : A.PosDef) (d : 1 ≤ A.det)
    {c : ℝ} (c₁ : 1 ≤ c)
    (h : (c • (1 : Matrix κ κ ℝ) - A).PosSemidef) {t : ℕ} (ht : Fintype.card κ ≤ t) :
      (c ^ t • A - 1).PosSemidef := by
  have up (i) : hA.1.eigenvalues i ≤ c := by
    have := h.dotProduct_mulVec_nonneg (hA.1.eigenvectorBasis i)
    have n : (hA.1.eigenvectorBasis i : κ → ℝ) ⬝ᵥ hA.1.eigenvectorBasis i = 1 := by
      have := real_inner_self_eq_norm_sq (hA.1.eigenvectorBasis i)
      rwa [hA.1.eigenvectorBasis.norm_eq_one i, one_pow, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] at this
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, hA.1.mulVec_eigenvectorBasis, ← sub_smul,
      dotProduct_smul, n,
      smul_eq_mul, mul_one] at this
    linarith
  have low (i) : 1 ≤ c ^ t * hA.1.eigenvalues i := by
    rw [hA.1.det_eq_prod_eigenvalues, ← prod_erase_mul _ _ (mem_univ i)] at d
    refine d.trans (mul_le_mul_of_nonneg_right ((prod_le_prod₀ (fun j _ =>
      (hA.eigenvalues_pos j).le)
      fun j _ => up j).trans ?_) (hA.eigenvalues_pos i).le)
    rw [prod_const]
    exact pow_le_pow_right₀ c₁ ((card_le_univ _).trans ht)
  have e : c ^ t • A - 1 = (hA.1.eigenvectorUnitary : Matrix κ κ ℝ) * diagonal (fun i =>
    c ^ t * hA.1.eigenvalues i - 1) *
      (hA.1.eigenvectorUnitary : Matrix κ κ ℝ)ᴴ := by
    conv_lhs => rw [hA.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [show (diagonal fun i =>
      c ^ t * hA.1.eigenvalues i - 1) = c ^ t • diagonal hA.1.eigenvalues - 1 by
      ext i j
      by_cases o : i = j <;> simp [o], Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem hA.1.eigenvectorUnitary.2, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [e]
  exact (PosSemidef.diagonal fun i => sub_nonneg.2 (low i)).mul_mul_conjTranspose_same _

open scoped MatrixOrder in
theorem IsPolarizationOfExponent.polarization_comparison {j : Matrix κ κ ℝ} {E E₁ : Matrix κ κ ℤ} {k H t : ℕ}
    (hE : IsPolarizationOfExponent j E k)
    (k₀ : k ≠ 0) (h₁ : (jᵀ * E₁.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (H • E - E₁).map ((↑) : ℤ →
      ℝ)).PosSemidef)
    (ht : Fintype.card κ ≤ t) :
      (jᵀ * ((k * (k * H + 1) ^ t) • E₁ - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨E', hle_121⟩ := hE.exponent
  obtain ⟨U, hU, e⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hE.positive.isStrictlyPositive
  have cast (a : ℕ) (X Y : Matrix κ κ ℤ) : jᵀ * (a • X - Y).map ((↑) : ℤ → ℝ) =
      (a : ℝ) • (jᵀ * X.map (↑)) - jᵀ * Y.map (↑) := by
    rw [← Matrix.mul_smul, ← Matrix.mul_sub]
    congr 1
    ext
    simp only [map_apply, Matrix.sub_apply, Matrix.smul_apply]
    simp
  rw [cast] at h ⊢
  have k₁ : (0 : ℝ) < k := Nat.cast_pos.2 k₀.bot_lt
  have d : (k : ℝ) ^ Fintype.card κ * (jᵀ * E₁.map ((↑) : ℤ → ℝ)).det = (E' * E₁).det *
    (jᵀ * E.map ((↑) : ℤ → ℝ)).det := by
    have := congrArg (fun X => ((X.det : ℤ) : ℝ)) hle_121
    simp only [det_mul, det_smul, det_one, Int.cast_mul, mul_one, Int.cast_pow, Int.cast_natCast,
      ← Nat.cast_smul_eq_nsmul ℤ, ← Int.cast_det] at this ⊢
    rw [← this]
    ring
  have d₁ : (1 : ℝ) ≤ (E' * E₁).det := by
    exact_mod_cast Int.cast_pos (R := ℝ).1 ((mul_pos_iff_of_pos_right hE.positive.det_pos).1
      (d ▸ mul_pos (pow_pos k₁ _) h₁.det_pos))
  have hP := hE.positive
  generalize jᵀ * E.map ((↑) : ℤ → ℝ) = P at h d e hP ⊢
  generalize jᵀ * E₁.map ((↑) : ℤ → ℝ) = Q at h d h₁ ⊢
  obtain ⟨U, rfl⟩ := hU
  have one : (U⁻¹).1ᴴ * P * (U⁻¹).1 = 1 := by
    rw [e, star_eq_conjTranspose, ← Matrix.mul_assoc, ← conjTranspose_mul, Units.mul_inv,
      conjTranspose_one,
      Matrix.one_mul, Units.mul_inv]
  have back (X : Matrix κ κ ℝ) : U.1ᴴ * ((U⁻¹).1ᴴ * X * (U⁻¹).1) * U.1 = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, Units.inv_mul,
      conjTranspose_one, Matrix.one_mul,
      Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have A := (h₁.smul k₁).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (U⁻¹).isUnit)
  have key := scaled_matrix_sub_one_pos_semidef A (c := (k * H + 1 : ℕ)) (t := t) (by
    have := congrArg det one
    rw [det_mul, det_mul, det_one] at this
    rw [det_mul, det_mul, det_smul, d]
    nlinarith) (Nat.one_le_cast.2 (Nat.le_add_left _ _)) (by
    convert (((h.smul k₁.le).add hP.posSemidef).conjTranspose_mul_mul_same (U⁻¹).1) using 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub,
      smul_smul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_smul, one_smul, one]
    abel) ht
  convert key.conjTranspose_mul_mul_same U.1 using 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, back, e,
    star_eq_conjTranspose,
    smul_smul, Nat.cast_mul, Nat.cast_pow, mul_comm]

end NumberFieldEmbeddings_1

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds
namespace NumberFieldEmbeddings_1

open CategoryTheory in
theorem CompatiblePolynomialPresentation.the_101 {K : faltings_data} {x : intermediate_field_type} {A B : AbelianVariety_2 K}
    (h : CompatiblePolynomialPresentation x B) (i : Isomorphic_1 A B) :
    CompatiblePolynomialPresentation x A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨p, q, c, origin, points⟩ := h
  have mor : ∀ P : faltings_model_data A, (φ P).point_morphism = P.point_morphism ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨p, q, AffineRatioCover.exi_108 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [AffineRatioCover.pullback_point_condition_iff c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (AffineRatioCover.pullback_point_condition_iff c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.point_morphism_1 ≫ f.inv), (AffineRatioCover.pullback_point_condition_iff c f _ y).2 ?_⟩
    have : P.point_morphism = ((P.point_morphism_1 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds
namespace NumberFieldEmbeddings_1

open Matrix

section dedekind_ideal_condition_11
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' : Matrix κ κ ℝ} {E a : Matrix κ κ ℤ}
    {k k' : ℕ}

omit [DecidableEq κ] in
private theorem matrix_cast_mul (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem IsPolarizationOfExponent.torus_approximation_of_linear_maps (h : IsPolarizationOfExponent j' E k) (unit : IsUnit a)
    (linear : matrix_correspondence j j' a) :
    IsPolarizationOfExponent j (aᵀ * E * a) k := by
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  obtain ⟨E', hle_121⟩ := h.exponent
  refine ⟨by simp [h.alternating, mul_assoc], ?_, b * E' * bᵀ, ?_⟩
  · have real : IsUnit (a.map ((↑) : ℤ → ℝ)) := unit.map (Int.castRingHom ℝ).mapMatrix
    have pos := h.positive.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit real)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul,
      ← show _ = _ from linear, transpose_mul,
      mul_assoc jᵀ, mul_assoc jᵀ, ← transpose_map, ← matrix_cast_mul, ← matrix_cast_mul] at pos
  · calc _ = b * (E' * (a * b)ᵀ * E) * a := by simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [right, transpose_one, mul_one, hle_121, mul_smul_comm, smul_mul_assoc, mul_one,
        left]

omit [DecidableEq κ] in
private theorem integral_matrix_pair_condition.torus_approximation_of_linear_maps {r r' : Matrix κ κ arithmetic_scheme_data} {c : arithmetic_scheme_data}
    (h : integral_matrix_pair_condition r' c E E)
    (ha : mat_104 r r' a a) : integral_matrix_pair_condition r c (aᵀ * E * a) (aᵀ * E * a) := by
  unfold integral_matrix_pair_condition mat_104 at *
  rw [matrix_cast_mul, matrix_cast_mul, transpose_map]
  calc _ = (a.map (↑) * r)ᵀ * E.map (↑) * (a.map (↑) * r) := by simp only [transpose_mul, mul_assoc]
    _ = (a.map (↑))ᵀ * (r'ᵀ * E.map (↑) * r') * a.map (↑) := by
      simp only [← ha, transpose_mul, mul_assoc]
    _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc]

end dedekind_ideal_condition_11

open CategoryTheory

private theorem preserves_thresholds_of_point_composition {K : faltings_data} {A B : AbelianVariety_2 K} {f : A.X ⟶ B.X}
    {φ : faltings_model_data A →+ faltings_model_data B}
    (h : ∀ P, (φ P).point_morphism_1 = P.point_morphism_1 ≫ f) : preserves_translated_thresholds_1 φ :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by
    rw [Category.assoc, Over.w, Limits.pullback.condition], fun P s h₁ _ => by
    rw [← Category.assoc, h₁]
    exact congrArg CommaMorphism.left (h P)⟩

theorem Isomorphic_1.projective_matrix_descent {K : faltings_data} [NumberField K] {A B : AbelianVariety_2 K}
    (h : Isomorphic_1 A B) {e : base_field →+* ℂ} {g : ℕ}
    (F : Com_100 A e g) (F' : Com_100 B e g) : ∃ a : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, IsUnit a ∧
      matrix_correspondence F.complex F'.complex a ∧ ∀ s, mat_104 (F.law s) (F'.law s) a a := by
  obtain ⟨f, φ, hφ⟩ := h
  have left : Function.LeftInverse (fun P : faltings_model_data B =>
    (Additive.ofMul (P.point_morphism_1 ≫ f.inv) : faltings_model_data A)) φ := fun P =>
    congrArg Additive.ofMul ((congrArg (· ≫ f.inv) (hφ P)).trans (by
      rw [Category.assoc, f.hom_inv_id]
      exact Category.comp_id _))
  have right : Function.RightInverse (fun P : faltings_model_data B =>
    (Additive.ofMul (P.point_morphism_1 ≫ f.inv) : faltings_model_data A)) φ := fun P => by
    refine Additive.toMul.injective ((hφ _).trans ?_)
    change (P.point_morphism_1 ≫ f.inv) ≫ f.hom = P.point_morphism_1
    rw [Category.assoc, f.inv_hom_id, Category.comp_id]
  obtain ⟨a, la, ha⟩ := F.exists_matrix_correspondence F' (preserves_thresholds_of_point_composition hφ)
  obtain ⟨b, -, hb⟩ :=
    F'.exists_matrix_correspondence F (preserves_thresholds_of_point_composition (φ := φ.inverse _ left right) fun _ => rfl)
  have h₁ : F.matrix_represents_threshold_map F (AddMonoidHom.id _) (b * a) := fun q => by
    rw [matrix_cast_mul, ← mulVec_mulVec, ← hb, ← ha]
    exact (left _).symm
  have h₂ : F.matrix_represents_threshold_map F (AddMonoidHom.id _) 1 := fun q => by
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl
  have one := (Com_100.smul_torsion_equivariance h₁ h₂ 1).2 fun _ _ => rfl
  rw [mat_104, map_one, one_mul, mul_one] at one
  refine ⟨a, IsUnit.of_mul_eq_one_right b (arithmetic_scheme_data.map_injective_1 one), la, fun s =>
    (Com_100.smul_torsion_equivariance ha ha s).2 fun N m =>
      Additive.toMul.injective (Eq.trans ?_ (hφ _).symm)⟩
  change spec_over_field_map _ (base_field_automorphism_comp_algebra_map s) ≫ (φ _).point_morphism_1 =
    (spec_over_field_map _ (base_field_automorphism_comp_algebra_map s) ≫ integral_realization_type.point_morphism_1 _) ≫ f.hom
  rw [hφ, Category.assoc]

theorem computable_number_field_matrix_1 : Computable torus_approximation_matrix_bound := by
  have h := computable_modular_matrix
  have f : Computable fun t : ℕ => t.factorial := IntegerArithmetic_1.computable_factorial_2 .id
  exact IntegerArithmetic_1.computable_pointwise_add_2 h (IntegerArithmetic_1.computable_mul_3 f
    (IntegerArithmetic_1.computable_pointwise_pow (IntegerArithmetic_1.computable_pointwise_add_2
    (IntegerArithmetic_1.computable_mul_3 f h) (.const 1)) .id))

private theorem pos_semidef_smul_sub_mono {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ}
    {X Y : Matrix κ κ ℤ} {m n : ℕ}
    (hX : (jᵀ * X.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (m • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef)
      (le : m ≤ n) :
    (jᵀ * (n • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [succ_nsmul, add_sub_right_comm, Matrix.map_add _ Int.cast_add, mul_add]
    exact ih.add hX.posSemidef

theorem Isomorphic_1.integral_period_matrix_comparison {K : faltings_data} [NumberField K] {A B : AbelianVariety_2 K}
    (iso : Isomorphic_1 A B) {e : base_field →+* ℂ}
    {g t : ℕ} (F : Com_100 A e g) (F' : Com_100 B e g) {χ : faltings_field_data K →* arithmetic_scheme_data}
    {E E' : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ} (ht : 2 * g ≤ t) (dual : complex_structure_condition F.complex t.factorial)
    (hE : IsPolarizationOfExponent F.complex E t.factorial) (hle_121 : IsPolarizationOfExponent F'.complex E' t.factorial)
    (inv : ∀ s, integral_matrix_pair_condition (F.law s) (χ s) E E) (inv' : ∀ s,
      integral_matrix_pair_condition (F'.law s) (χ s) E' E') :
    ∃ a : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, IsUnit a ∧ matrix_correspondence F.complex F'.complex a ∧
      (∀ s, mat_104 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (torus_approximation_matrix_bound t • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
        (F.complexᵀ * (torus_approximation_matrix_bound t • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨a, unit, la, coeff_add_2⟩ := iso.projective_matrix_descent F F'
  have card : Fintype.card (polynomial_map_family_condition g) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨u, unit', root_system_element, eventually_one_le_weighted_norm_sq, small⟩ :=
    equivariant_integer_matrix_bound _ _ F.complex F.law χ E (aᵀ * E' * a) t card dual hE
    (hle_121.torus_approximation_of_linear_maps unit la) inv (fun s => (inv' s).torus_approximation_of_linear_maps (coeff_add_2 s)) fun s a ha =>
      (number_field_matrix_spec K A A e g F F a ha).1 s
  have linear : matrix_correspondence F.complex F'.complex (a * u) := by
    unfold matrix_correspondence at *
    rw [matrix_cast_mul, mul_assoc, root_system_element, ← mul_assoc, la, mul_assoc]
  have pos := (hle_121.torus_approximation_of_linear_maps (unit.mul unit') linear).positive
  rw [show uᵀ * (aᵀ * E' * a) * u = (a * u)ᵀ * E' * (a * u) by
    simp only [transpose_mul, mul_assoc]] at small
  refine ⟨a * u, unit.mul unit', linear, fun s => ?_, pos_semidef_smul_sub_mono hE.positive small le_self_add,
    pos_semidef_smul_sub_mono pos (hE.polarization_comparison t.factorial_ne_zero pos small card) le_add_self⟩
  rw [mat_104, matrix_cast_mul, ← mul_assoc, coeff_add_2 s, mul_assoc, eventually_one_le_weighted_norm_sq s, mul_assoc]

end NumberFieldEmbeddings_1

end

section

namespace NumberFieldEmbeddings_1

variable {β D S : ℕ → ℕ}

theorem degree_bound_of_uniformization (h : ∀ n, uniformization_principle (β n) n fun F => complex_structure_condition F.complex (D n).factorial) :
    number_field_degree_bound_condition_1 β fun n k => torus_approximation_matrix_bound (D n + k + 2 * β n) := by
  intro n k K _ A e g F hb hg hK good B F' χ E E' _ hE hle_121 inv inv' iso
  have d : k.factorial ∣ (D n + k + 2 * β n).factorial :=
    Nat.factorial_dvd_factorial (le_add_right le_add_self)
  exact iso.integral_period_matrix_comparison F F' (le_add_left (Nat.mul_le_mul_left 2 hg))
    ((h n K A e g F hb hg hK good).integral_condition_of_dvd
    (Nat.factorial_dvd_factorial (le_add_right le_self_add))) (hE.integral_condition_of_dvd d) (hle_121.integral_condition_of_dvd d) inv inv'

namespace denominator_number_field_valuation_condition

theorem matrix_bound_of_frame (s : ∀ n, frame_index_condition (β n) n (S n)) :
    number_field_degree_bound_condition_1 β fun n k => computable_parameter_bound_1 (β n) (S n) k :=
  degree_bound_of_uniformization (D := fun n => field_degree_bound_4 (S n + 16 * β n)) fun n K _ A e g F hb hg hK good =>
    ((s n).exists_factorial_polarization le_rfl K A e g F hb hg hK good).1

end denominator_number_field_valuation_condition

end NumberFieldEmbeddings_1

end
