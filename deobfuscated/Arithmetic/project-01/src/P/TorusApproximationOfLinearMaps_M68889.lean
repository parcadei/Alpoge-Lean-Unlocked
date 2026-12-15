import P.ProjectiveMatrixDescent_M33288
import P.ExistsIntegralTraceDenominator_M67127
import P.PolarizationComparison_M30911
import P.BoundedFieldList_M18848

namespace NumberFieldEmbeddings_1

open Matrix Eff_100

section dedekind_ideal_condition_11
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' : Matrix κ κ ℝ} {E a : Matrix κ κ ℤ} {k k' : ℕ}

omit [DecidableEq κ] in
private theorem map_int_cast_mul_2 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem IsPolarizationOfExponent.torus_approximation_of_linear_maps (h : IsPolarizationOfExponent j' E k) (unit : IsUnit a) (linear : matrix_correspondence j j' a) :
    IsPolarizationOfExponent j (aᵀ * E * a) k := by
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  obtain ⟨E', hle_121⟩ := h.exponent
  refine ⟨by simp [h.alternating, mul_assoc], ?_, b * E' * bᵀ, ?_⟩
  · have real : IsUnit (a.map ((↑) : ℤ → ℝ)) := unit.map (Int.castRingHom ℝ).mapMatrix
    have pos := h.positive.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit real)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← show _ = _ from linear, transpose_mul,
      mul_assoc jᵀ, mul_assoc jᵀ, ← transpose_map, ← map_int_cast_mul_2, ← map_int_cast_mul_2] at pos
  · calc _ = b * (E' * (a * b)ᵀ * E) * a := by simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [right, transpose_one, mul_one, hle_121, mul_smul_comm, smul_mul_assoc, mul_one, left]

omit [DecidableEq κ] in
private theorem integral_matrix_pair_condition.torus_approximation_of_linear_maps {r r' : Matrix κ κ arithmetic_scheme_data} {c : arithmetic_scheme_data} (h : integral_matrix_pair_condition r' c E E)
    (ha : mat_104 r r' a a) : integral_matrix_pair_condition r c (aᵀ * E * a) (aᵀ * E * a) := by
  unfold integral_matrix_pair_condition mat_104 at *
  rw [map_int_cast_mul_2, map_int_cast_mul_2, transpose_map]
  calc _ = (a.map (↑) * r)ᵀ * E.map (↑) * (a.map (↑) * r) := by simp only [transpose_mul, mul_assoc]
    _ = (a.map (↑))ᵀ * (r'ᵀ * E.map (↑) * r') * a.map (↑) := by simp only [← ha, transpose_mul, mul_assoc]
    _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc]

end dedekind_ideal_condition_11

open CategoryTheory

private theorem preserves_thresholds_of_point_composition {K : Equ_100} {A B : Abe_100 K} {f : A.X ⟶ B.X} {φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B}
    (h : ∀ P, (φ P).hom = P.hom ≫ f) : preserves_translated_thresholds_1 φ :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by rw [Category.assoc, Over.w, Limits.pullback.condition], fun P s h₁ _ => by
    rw [← Category.assoc, h₁]
    exact congrArg CommaMorphism.left (h P)⟩

theorem Isomorphic_1.projective_matrix_descent {K : Equ_100} [NumberField K] {A B : Abe_100 K} (h : Isomorphic_1 A B) {e : Alg_100 →+* ℂ} {g : ℕ}
    (F : Com_100 A e g) (F' : Com_100 B e g) : ∃ a : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, IsUnit a ∧
      matrix_correspondence F.complex F'.complex a ∧ ∀ s, mat_104 (F.law s) (F'.law s) a a := by
  obtain ⟨f, φ, hφ⟩ := h
  have left : Function.LeftInverse (fun P : TranslatedThresholdFamily B => (Additive.ofMul (P.hom ≫ f.inv) : TranslatedThresholdFamily A)) φ := fun P =>
    congrArg Additive.ofMul ((congrArg (· ≫ f.inv) (hφ P)).trans (by
      rw [Category.assoc, f.hom_inv_id]
      exact Category.comp_id _))
  have right : Function.RightInverse (fun P : TranslatedThresholdFamily B => (Additive.ofMul (P.hom ≫ f.inv) : TranslatedThresholdFamily A)) φ := fun P => by
    refine Additive.toMul.injective ((hφ _).trans ?_)
    change (P.hom ≫ f.inv) ≫ f.hom = P.hom
    rw [Category.assoc, f.inv_hom_id, Category.comp_id]
  obtain ⟨a, la, ha⟩ := F.exists_matrix_correspondence F' (preserves_thresholds_of_point_composition hφ)
  obtain ⟨b, -, hb⟩ := F'.exists_matrix_correspondence F (preserves_thresholds_of_point_composition (φ := φ.inverse _ left right) fun _ => rfl)
  have h₁ : F.matrix_represents_threshold_map F (AddMonoidHom.id _) (b * a) := fun q => by
    rw [map_int_cast_mul_2, ← mulVec_mulVec, ← hb, ← ha]
    exact (left _).symm
  have h₂ : F.matrix_represents_threshold_map F (AddMonoidHom.id _) 1 := fun q => by
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl
  have one := (Com_100.smul_torsion_equivariance h₁ h₂ 1).2 fun _ _ => rfl
  rw [mat_104, map_one, one_mul, mul_one] at one
  refine ⟨a, IsUnit.of_mul_eq_one_right b (arithmetic_scheme_data.map_injective_1 one), la, fun s =>
    (Com_100.smul_torsion_equivariance ha ha s).2 fun N m => Additive.toMul.injective (Eq.trans ?_ (hφ _).symm)⟩
  change induced_scheme_morphism_1 _ (automorphism_fixes_base_map s) ≫ (φ _).hom = (induced_scheme_morphism_1 _ (automorphism_fixes_base_map s) ≫ WittCoordinateLift.hom _) ≫ f.hom
  rw [hφ, Category.assoc]

def torus_approximation_matrix_bound (t : ℕ) : ℕ := modular_matrix_size t + t.factorial * (t.factorial * modular_matrix_size t + 1) ^ t

theorem computable_number_field_matrix_1 : Computable torus_approximation_matrix_bound := by
  have h := computable_modular_matrix
  have f : Computable fun t : ℕ => t.factorial := ind_102.val_166.counting_profile_condition_factorial .id
  exact ind_102.val_166.add h (ind_102.val_166.mul f (ind_102.val_166.pow (ind_102.val_166.add (ind_102.val_166.mul f h) (.const 1)) .id))

private theorem pos_semidef_smul_sub_mono {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {X Y : Matrix κ κ ℤ} {m n : ℕ}
    (hX : (jᵀ * X.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (m • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef) (le : m ≤ n) :
    (jᵀ * (n • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [succ_nsmul, add_sub_right_comm, Matrix.map_add _ Int.cast_add, mul_add]
    exact ih.add hX.posSemidef

theorem Isomorphic_1.integral_period_matrix_comparison {K : Equ_100} [NumberField K] {A B : Abe_100 K} (iso : Isomorphic_1 A B) {e : Alg_100 →+* ℂ}
    {g t : ℕ} (F : Com_100 A e g) (F' : Com_100 B e g) {χ : compatible_group_actions K →* arithmetic_scheme_data}
    {E E' : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ} (ht : 2 * g ≤ t) (dual : complex_structure_condition F.complex t.factorial)
    (hE : IsPolarizationOfExponent F.complex E t.factorial) (hle_121 : IsPolarizationOfExponent F'.complex E' t.factorial)
    (inv : ∀ s, integral_matrix_pair_condition (F.law s) (χ s) E E) (inv' : ∀ s, integral_matrix_pair_condition (F'.law s) (χ s) E' E') :
    ∃ a : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, IsUnit a ∧ matrix_correspondence F.complex F'.complex a ∧
      (∀ s, mat_104 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (torus_approximation_matrix_bound t • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
        (F.complexᵀ * (torus_approximation_matrix_bound t • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨a, unit, la, coeff_add_2⟩ := iso.projective_matrix_descent F F'
  have card : Fintype.card (polynomial_map_family_condition g) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨u, unit', root_system_element, eventually_one_le_weighted_norm_sq, small⟩ := equivariant_integer_matrix_bound _ _ F.complex F.law χ E (aᵀ * E' * a) t card dual hE
    (hle_121.torus_approximation_of_linear_maps unit la) inv (fun s => (inv' s).torus_approximation_of_linear_maps (coeff_add_2 s)) fun s a ha => (number_field_matrix_spec K A A e g F F a ha).1 s
  have linear : matrix_correspondence F.complex F'.complex (a * u) := by
    unfold matrix_correspondence at *
    rw [map_int_cast_mul_2, mul_assoc, root_system_element, ← mul_assoc, la, mul_assoc]
  have pos := (hle_121.torus_approximation_of_linear_maps (unit.mul unit') linear).positive
  rw [show uᵀ * (aᵀ * E' * a) * u = (a * u)ᵀ * E' * (a * u) by simp only [transpose_mul, mul_assoc]] at small
  refine ⟨a * u, unit.mul unit', linear, fun s => ?_, pos_semidef_smul_sub_mono hE.positive small le_self_add,
    pos_semidef_smul_sub_mono pos (hE.polarization_comparison t.factorial_ne_zero pos small card) le_add_self⟩
  rw [mat_104, map_int_cast_mul_2, ← mul_assoc, coeff_add_2 s, mul_assoc, eventually_one_le_weighted_norm_sq s, mul_assoc]

theorem matrix_condition_of_computable {β : ℕ → ℕ} (hβ : Computable β) (b : number_field_matrix_bound_13 β) : intermediate_field_condition_44 β := by
  obtain ⟨H, hH, b⟩ := b
  refine ⟨fun n k => torus_approximation_matrix_bound (H n + k + 2 * β n), computable_number_field_matrix_1.comp (by fun_prop),
    fun n k K _ A e g F hb hg hK good B F' χ E E' _ hE hle_121 inv inv' iso => ?_⟩
  have d : k.factorial ∣ (H n + k + 2 * β n).factorial := Nat.factorial_dvd_factorial (by omega)
  exact (iso.integral_period_matrix_comparison F F' (by omega) ((b n K A e g F hb hg hK good).1.integral_condition_of_dvd
    (Nat.factorial_dvd_factorial (by omega))) (hE.integral_condition_of_dvd d) (hle_121.integral_condition_of_dvd d) inv inv').imp
      fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end NumberFieldEmbeddings_1
