module
public import P.CommonFormallyEtaleHypersurfaceChart_M18985

@[expose] public section

noncomputable section
namespace w_arith.V.ArithmeticReduction
open MvPolynomial w_arith.V
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open w_arith.exists_symplectic_action_with_shift.DifferentialExactness (InvertibleGeneratorFrames)

namespace prime_polynomial_data

variable {γ Φ B : Type} {s : ℕ} {Λ : Type} [CommRing Λ] (c : γ → Λ)

def specialize_left_variables_2 {ι : Type} : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι Λ :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (c g)) X)

theorem eval_nested_eq_eval_specialization {ι A : Type} [CommRing A] (f : Λ →+* A) (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_nested_mv_polynomial (f ∘ c) x φ = eval₂ f x (specialize_left_variables_2 c φ) := by
  have h : eval_nested_mv_polynomial (f ∘ c) x = (eval₂Hom f x).comp (specialize_left_variables_2 c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int ((eval_nested_mv_polynomial (f ∘ c) x).comp C)
        (((eval₂Hom f x).comp (specialize_left_variables_2 c)).comp C)) r
    · rintro (g | i) <;> simp [eval_nested_mv_polynomial, specialize_left_variables_2]
  exact RingHom.congr_fun h φ

theorem specialize_left_pderiv_right {ι : Type} (o : ι) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    specialize_left_variables_2 c (pderiv (Sum.inr o) φ) = pderiv o (specialize_left_variables_2 c φ) := by
  classical
  induction φ using MvPolynomial.induction_on with
  | C a => simp [specialize_left_variables_2, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : specialize_left_variables_2 c (pderiv (Sum.inr o) (X n)) = pderiv o (specialize_left_variables_2 c (X n)) := by
      rcases n with g | j
      · simp [specialize_left_variables_2, pderiv_X, Pi.single_apply]
      · by_cases h : j = o
        · subst h; simp [specialize_left_variables_2, pderiv_X]
        · simp [specialize_left_variables_2, pderiv_X, Pi.single_apply, h]
    simp only [pderiv_mul, map_add, map_mul, hp, hX]

theorem total_degree_specialize_left_le {ι : Type} (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    (specialize_left_variables_2 c φ).totalDegree ≤ φ.totalDegree := by
  classical
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine le_trans ?_ (le_totalDegree hd)
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  have hC : (specialize_left_variables_2 c (C (φ.coeff d) : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree = 0 := by
    rw [specialize_left_variables_2, coe_eval₂Hom, eval₂_C, eq_intCast, ← map_intCast (C : Λ →+* MvPolynomial ι Λ), totalDegree_C]
  rw [hC, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_pow]
  refine (totalDegree_pow _ _).trans ?_
  have hX : (specialize_left_variables_2 c (X i : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree ≤ 1 := by
    rcases i with g | j
    · simp [specialize_left_variables_2]
    · simpa [specialize_left_variables_2, X] using totalDegree_monomial_le (Finsupp.single j 1) (1 : Λ)
  calc d i * _ ≤ d i * 1 := Nat.mul_le_mul_left _ hX
    _ = d i := mul_one _

theorem solution_map {A : Type} [CommRing A] (k : Λ →+* A) {I : Ideal (MvPolynomial γ ℤ)}
    (hc : graded_configuration_bound I c) : graded_configuration_bound I (k ∘ c) := by
  intro g hg
  have h : aeval (k ∘ c) g = k (aeval c g) := by
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  rw [h, hc g hg, map_zero]

variable (𝓜 : ProjectiveImageCriterion γ s Φ B)

def den : MvPolynomial (Fin s) Λ := specialize_left_variables_2 c 𝓜.dl

abbrev Loc : Type := Localization.Away (den c 𝓜)

def polynomial_localization_map : MvPolynomial (γ ⊕ Fin s) ℤ →+* Loc c 𝓜 := (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜)).comp (specialize_left_variables_2 c)

def alg_hom_eq_of_separable_pow : Polynomial (Loc c 𝓜) := 𝓜.W.map (polynomial_localization_map c 𝓜)

abbrev SmoothCoordinateFrame : Type := AdjoinRoot (alg_hom_eq_of_separable_pow c 𝓜)

def relative_differential_annulus_bound : MvPolynomial (γ ⊕ Fin s) ℤ →+* SmoothCoordinateFrame c 𝓜 := (AdjoinRoot.of _).comp (polynomial_localization_map c 𝓜)

def coordinate_functional (i : Fin s) : SmoothCoordinateFrame c 𝓜 := AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (X i))

def exists_aeval_compatible_specialization : SmoothCoordinateFrame c 𝓜 := AdjoinRoot.root _

theorem is_unit_specialized_denominator : IsUnit (relative_differential_annulus_bound c 𝓜 𝓜.dl) :=
  (IsLocalization.Away.algebraMap_isUnit (den c 𝓜)).map (AdjoinRoot.of _)

def smooth_coordinate_frame_1 : SmoothCoordinateFrame c 𝓜 := ↑(is_unit_specialized_denominator c 𝓜).unit⁻¹

def gen (f : Φ) : SmoothCoordinateFrame c 𝓜 := smooth_coordinate_frame_1 c 𝓜 * (𝓜.el f).eval₂ (relative_differential_annulus_bound c 𝓜) (exists_aeval_compatible_specialization c 𝓜)

theorem algebra_map_variable_tower (a : Λ) :
    algebraMap Λ (SmoothCoordinateFrame c 𝓜) a = AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    IsScalarTower.algebraMap_apply Λ (MvPolynomial (Fin s) Λ) (Loc c 𝓜), MvPolynomial.algebraMap_eq]

theorem eval_nested_eq_annulus_bound : eval_nested_mv_polynomial (algebraMap Λ (SmoothCoordinateFrame c 𝓜) ∘ c) (coordinate_functional c 𝓜) = relative_differential_annulus_bound c 𝓜 := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact RingHom.congr_fun (RingHom.ext_int ((eval_nested_mv_polynomial (algebraMap Λ (SmoothCoordinateFrame c 𝓜) ∘ c) (coordinate_functional c 𝓜)).comp C)
      ((relative_differential_annulus_bound c 𝓜).comp C)) r
  · rintro (g | i)
    · simp [eval_nested_mv_polynomial, relative_differential_annulus_bound, polynomial_localization_map, specialize_left_variables_2, algebra_map_variable_tower]
    · simp [eval_nested_mv_polynomial, relative_differential_annulus_bound, polynomial_localization_map, specialize_left_variables_2, coordinate_functional]

theorem eval_subst_eq_eval_nested {ι A : Type} [CommRing A] [Algebra Λ A] (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (specialize_left_variables_2 c φ) = eval_nested_mv_polynomial (algebraMap Λ A ∘ c) x φ := by
  rw [aeval_def, eval_nested_eq_eval_specialization]

theorem aeval_specialize_left_variables (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (coordinate_functional c 𝓜) (specialize_left_variables_2 c φ) = relative_differential_annulus_bound c 𝓜 φ := by
  rw [eval_subst_eq_eval_nested, eval_nested_eq_annulus_bound]

theorem specialized_polynomial_eval_zero : 𝓜.W.eval₂ (relative_differential_annulus_bound c 𝓜) (exists_aeval_compatible_specialization c 𝓜) = 0 := by
  rw [relative_differential_annulus_bound, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

theorem denominator_mul_gen_eq_eval (f : Φ) :
    relative_differential_annulus_bound c 𝓜 𝓜.dl * gen c 𝓜 f = (𝓜.el f).eval₂ (relative_differential_annulus_bound c 𝓜) (exists_aeval_compatible_specialization c 𝓜) := by
  rw [gen, smooth_coordinate_frame_1, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem statement_proved_2 {I : Ideal (MvPolynomial γ ℤ)} (h_le_5751 : projective_ideal_condition 𝓜 I) (hc : graded_configuration_bound I c) :
    IsUnit (eval_polynomial_mv_polynomial (algebraMap Λ (SmoothCoordinateFrame c 𝓜) ∘ c) (coordinate_functional c 𝓜) (exists_aeval_compatible_specialization c 𝓜) (Polynomial.derivative 𝓜.W)) ∧
    (∀ f, gen c 𝓜 f * gen c 𝓜 (𝓜.inv f) = 1) ∧ (∀ i, gen c 𝓜 (𝓜.fr 𝓜.root i) = coordinate_functional c 𝓜 i) ∧
    gen c 𝓜 (𝓜.normalized_coordinate_ratio 𝓜.root) = ∏ i, coordinate_functional c 𝓜 i ∧
    ∀ β ≠ 𝓜.root, eval_nested_mv_polynomial (algebraMap Λ (SmoothCoordinateFrame c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (𝓜.P β) = 0 ∧
      gen c 𝓜 (𝓜.u β) *
        eval_nested_mv_polynomial (algebraMap Λ (SmoothCoordinateFrame c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * eval_nested_mv_polynomial (algebraMap Λ (SmoothCoordinateFrame c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β)
        (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.normalized_coordinate_ratio β) * gen c 𝓜 (𝓜.fr (𝓜.par β) (𝓜.pos β)) * gen c 𝓜 (𝓜.u' β) =
        -(gen c 𝓜 (𝓜.normalized_coordinate_ratio (𝓜.par β)) * gen c 𝓜 (𝓜.fr β (𝓜.pos β)) * gen c 𝓜 (𝓜.u β)) :=
  h_le_5751 (SmoothCoordinateFrame c 𝓜) (algebraMap Λ (SmoothCoordinateFrame c 𝓜) ∘ c) (coordinate_functional c 𝓜) (exists_aeval_compatible_specialization c 𝓜) (gen c 𝓜)
    (solution_map c _ hc) (by rw [eval_nested_eq_annulus_bound]; exact is_unit_specialized_denominator c 𝓜)
    (by rw [eval_polynomial_mv_polynomial, eval_nested_eq_annulus_bound]; exact specialized_polynomial_eval_zero c 𝓜)
    (fun f => by rw [eval_polynomial_mv_polynomial, eval_nested_eq_annulus_bound]; exact denominator_mul_gen_eq_eval c 𝓜 f)

def exists_extension_of_bounded_punctured (f : Φ) (a : ℕ) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  (𝓜.el f * Polynomial.X ^ a) %ₘ 𝓜.W

def polynomial_index_count [Fintype Φ] [Fintype B] : ℕ :=
  (∑ β, (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
    (∑ f, ∑ a : Fin (𝓜.W.natDegree + 1), ∑ b : Fin (𝓜.W.natDegree + 1),
      ((exists_extension_of_bounded_punctured 𝓜 f a).coeff b).totalDegree) + 1

theorem le_sum_univ {ι : Type} [Fintype ι] (h : ι → ℕ) (i : ι) : h i ≤ ∑ j, h j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem specialization_of_polynomial_relations (f : Φ) (a : ℕ) :
    relative_differential_annulus_bound c 𝓜 𝓜.dl * gen c 𝓜 f * exists_aeval_compatible_specialization c 𝓜 ^ a = ∑ b : Fin (𝓜.W.natDegree + 1),
      relative_differential_annulus_bound c 𝓜 ((exists_extension_of_bounded_punctured 𝓜 f a).coeff b) * exists_aeval_compatible_specialization c 𝓜 ^ (b : ℕ) := by
  have hm := 𝓜.monic.1
  have key : (𝓜.el f * Polynomial.X ^ a).eval₂ (relative_differential_annulus_bound c 𝓜) (exists_aeval_compatible_specialization c 𝓜) =
      (exists_extension_of_bounded_punctured 𝓜 f a).eval₂ (relative_differential_annulus_bound c 𝓜) (exists_aeval_compatible_specialization c 𝓜) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div (𝓜.el f * Polynomial.X ^ a) 𝓜.W]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, specialized_polynomial_eval_zero, zero_mul, add_zero]
    rfl
  have h1 : (𝓜.el f).eval₂ (relative_differential_annulus_bound c 𝓜) (exists_aeval_compatible_specialization c 𝓜) * exists_aeval_compatible_specialization c 𝓜 ^ a =
      (𝓜.el f * Polynomial.X ^ a).eval₂ (relative_differential_annulus_bound c 𝓜) (exists_aeval_compatible_specialization c 𝓜) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have exists_weighted_homogeneous_monic_relation : (exists_extension_of_bounded_punctured 𝓜 f a).natDegree < 𝓜.W.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hm)
  rw [denominator_mul_gen_eq_eval, h1, key, Polynomial.eval₂_eq_sum_range' (relative_differential_annulus_bound c 𝓜) exists_weighted_homogeneous_monic_relation, Finset.sum_range]

section Fintype
variable [Fintype Φ] [Fintype B] {I : Ideal (MvPolynomial γ ℤ)} (h_le_5751 : projective_ideal_condition 𝓜 I) (hc : graded_configuration_bound I c)
include h_le_5751 hc

theorem root_mul_prod_inverse_eq_one : gen c 𝓜 (𝓜.normalized_coordinate_ratio 𝓜.root) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr 𝓜.root i)) = 1 := by
  obtain ⟨-, hinv, scaled_root_bound, hph, -⟩ := statement_proved_2 c 𝓜 h_le_5751 hc
  rw [hph, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← scaled_root_bound i, hinv]

theorem gen_prod_eq_neg_parent (β : B) (hβ : β ≠ 𝓜.root) :
    gen c 𝓜 (𝓜.normalized_coordinate_ratio β) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β) =
      -(gen c 𝓜 (𝓜.normalized_coordinate_ratio (𝓜.par β)) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i))) * gen c 𝓜 (𝓜.u β)) := by
  obtain ⟨-, hinv, -, -, hst⟩ := statement_proved_2 c 𝓜 h_le_5751 hc
  obtain ⟨-, -, -, h⟩ := hst β hβ
  have e1 := (Finset.mul_prod_erase Finset.univ (fun i => gen c 𝓜 (𝓜.inv (𝓜.fr β i)))
    (Finset.mem_univ (𝓜.pos β))).symm
  have e2 : ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i)) = gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (𝓜.pos β))]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
  rw [e1, e2]
  linear_combination (gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * h -
    (gen c 𝓜 (𝓜.normalized_coordinate_ratio β) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β)) *
      hinv (𝓜.fr (𝓜.par β) (𝓜.pos β)) -
    (gen c 𝓜 (𝓜.normalized_coordinate_ratio (𝓜.par β)) * gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u β)) *
      hinv (𝓜.fr β (𝓜.pos β))

theorem eval_specialize_left (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (specialize_left_variables_2 c φ) = relative_differential_annulus_bound c 𝓜 φ := by
  have h : (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) = coordinate_functional c 𝓜 := funext (statement_proved_2 c 𝓜 h_le_5751 hc).2.2.1
  rw [h, aeval_specialize_left_variables]

theorem rel (β : B) (hβ : β ≠ 𝓜.root) :
    aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (specialize_left_variables_2 c (𝓜.P β)) = 0 ∧
      gen c 𝓜 (𝓜.u β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv none (specialize_left_variables_2 c (𝓜.P β))) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv (some (𝓜.pos β)) (specialize_left_variables_2 c (𝓜.P β))) = 1 := by
  have h_loc_9650 : (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β))) =
      𝓜.arg (gen c 𝓜) β := by
    funext o; cases o <;> rfl
  obtain ⟨h0, h1, h2, -⟩ := (statement_proved_2 c 𝓜 h_le_5751 hc).2.2.2.2 β hβ
  rw [h_loc_9650, ← specialize_left_pderiv_right, ← specialize_left_pderiv_right, eval_subst_eq_eval_nested, eval_subst_eq_eval_nested, eval_subst_eq_eval_nested]
  exact ⟨h0, h1, h2⟩

theorem exists_bounded_power_expansion (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    ∃ μ : Fin (𝓜.W.natDegree + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ polynomial_index_count 𝓜) ∧
      aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (den c 𝓜) * gen c 𝓜 x * exists_aeval_compatible_specialization c 𝓜 ^ (a : ℕ) =
        ∑ b, aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (μ b) * exists_aeval_compatible_specialization c 𝓜 ^ (b : ℕ) := by
  refine ⟨fun b => specialize_left_variables_2 c ((exists_extension_of_bounded_punctured 𝓜 x a).coeff b), fun b => ?_, ?_⟩
  · have h1 := total_degree_specialize_left_le c ((exists_extension_of_bounded_punctured 𝓜 x a).coeff b)
    have h2 : ((exists_extension_of_bounded_punctured 𝓜 x a).coeff b).totalDegree ≤ ∑ f, ∑ a : Fin (𝓜.W.natDegree + 1),
        ∑ b : Fin (𝓜.W.natDegree + 1), ((exists_extension_of_bounded_punctured 𝓜 f a).coeff b).totalDegree :=
      (le_sum_univ (fun b : Fin _ => ((exists_extension_of_bounded_punctured 𝓜 x a).coeff b).totalDegree) b).trans
        ((le_sum_univ (fun a : Fin _ => ∑ b : Fin _, ((exists_extension_of_bounded_punctured 𝓜 x a).coeff b).totalDegree) a).trans
          (le_sum_univ (fun f => ∑ a : Fin _, ∑ b : Fin _, ((exists_extension_of_bounded_punctured 𝓜 f a).coeff b).totalDegree) x))
    dsimp only
    unfold polynomial_index_count
    omega
  · simp only [den, eval_specialize_left c 𝓜 h_le_5751 hc]
    exact specialization_of_polynomial_relations c 𝓜 x a

def smooth_generator_frames : InvertibleGeneratorFrames Λ (SmoothCoordinateFrame c 𝓜) s (polynomial_index_count 𝓜) 𝓜.W.natDegree Φ B where
  gen := gen c 𝓜
  fr := 𝓜.fr
  fr' β i := 𝓜.inv (𝓜.fr β i)
  inv β i := (statement_proved_2 c 𝓜 h_le_5751 hc).2.1 _
  root := 𝓜.root
  par := 𝓜.par
  rk := 𝓜.rk
  pos := 𝓜.pos
  algebraic_of_affine_coordinates := 𝓜.algebraic_of_affine_coordinates
  adjoin_bound_of_root := 𝓜.adjoin_bound_of_root
  step := 𝓜.step
  P β := specialize_left_variables_2 c (𝓜.P β)
  u := 𝓜.u
  u' := 𝓜.u'
  deg β := by
    have h1 := total_degree_specialize_left_le c (𝓜.P β)
    have h2 : (𝓜.P β).totalDegree ≤ ∑ β, (𝓜.P β).totalDegree := le_sum_univ (fun β => (𝓜.P β).totalDegree) β
    unfold polynomial_index_count
    omega
  rel := rel c 𝓜 h_le_5751 hc
  jac β := gen c 𝓜 (𝓜.normalized_coordinate_ratio β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))
  root_mul_prod_inverse_eq_one := root_mul_prod_inverse_eq_one c 𝓜 h_le_5751 hc
  gen_prod_eq_neg_parent := gen_prod_eq_neg_parent c 𝓜 h_le_5751 hc
  δ := den c 𝓜
  ω a := exists_aeval_compatible_specialization c 𝓜 ^ (a : ℕ)
  pow_zero_eq := pow_zero _
  polynomial_eq_2 := by
    refine ⟨?_, ?_⟩
    · show IsUnit (aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (specialize_left_variables_2 c 𝓜.dl))
      rw [eval_specialize_left c 𝓜 h_le_5751 hc]
      exact is_unit_specialized_denominator c 𝓜
    · have := total_degree_specialize_left_le c 𝓜.dl
      show (specialize_left_variables_2 c 𝓜.dl).totalDegree ≤ polynomial_index_count 𝓜
      unfold polynomial_index_count
      omega
  table := exists_bounded_power_expansion c 𝓜 h_le_5751 hc

theorem smooth_frame_algebra_condition : paired_frame_condition 𝓜 c (smooth_generator_frames c 𝓜 h_le_5751 hc) := by
  obtain ⟨-, hinv, -⟩ := statement_proved_2 c 𝓜 h_le_5751 hc
  refine ⟨rfl, rfl, fun β => ?_, ?_⟩
  · show (gen c 𝓜 (𝓜.normalized_coordinate_ratio β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * ∏ i, gen c 𝓜 (𝓜.fr β i) =
      gen c 𝓜 (𝓜.normalized_coordinate_ratio β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one (fun i _ => by rw [mul_comm]; exact hinv _), mul_one]
  · intro S _ τ T Θ v hu hW wed_100
    have h_le_4882 : ∀ φ, eval₂Hom τ T (specialize_left_variables_2 c φ) = eval_nested_mv_polynomial (τ ∘ c) T φ := fun φ => (eval_nested_eq_eval_specialization c τ T φ).symm
    have hu0 : IsUnit (eval₂Hom τ T (den c 𝓜)) := by rw [den, h_le_4882]; exact hu
    obtain ⟨h_loc_24778, coefficient_norm_4, hL2⟩ : ∃ h_loc_24778 : Loc c 𝓜 →+* S, h_loc_24778.comp (polynomial_localization_map c 𝓜) = eval_nested_mv_polynomial (τ ∘ c) T ∧
        ∀ a, h_loc_24778 (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) = τ a :=
      ⟨IsLocalization.Away.lift (den c 𝓜) hu0,
        RingHom.ext fun φ => by rw [RingHom.comp_apply, polynomial_localization_map, RingHom.comp_apply, IsLocalization.Away.lift_eq, h_le_4882],
        fun a => by rw [IsLocalization.Away.lift_eq]; exact eval₂_C _ _ _⟩
    have hW' : (alg_hom_eq_of_separable_pow c 𝓜).eval₂ h_loc_24778 Θ = 0 := by
      rw [alg_hom_eq_of_separable_pow, Polynomial.eval₂_map, coefficient_norm_4]
      exact hW
    obtain ⟨χ, h_mem_1440, hθ, halg⟩ : ∃ χ : SmoothCoordinateFrame c 𝓜 →+* S, χ.comp (relative_differential_annulus_bound c 𝓜) = eval_nested_mv_polynomial (τ ∘ c) T ∧
        χ (exists_aeval_compatible_specialization c 𝓜) = Θ ∧ ∀ a, χ (algebraMap Λ (SmoothCoordinateFrame c 𝓜) a) = τ a :=
      ⟨AdjoinRoot.lift h_loc_24778 Θ hW',
        RingHom.ext fun φ => by rw [RingHom.comp_apply, relative_differential_annulus_bound, RingHom.comp_apply, AdjoinRoot.lift_of, ← coefficient_norm_4]; rfl,
        AdjoinRoot.lift_root hW',
        fun a => by rw [algebra_map_variable_tower, AdjoinRoot.lift_of, hL2]⟩
    refine ⟨χ, halg, fun f => ?_⟩
    have h1 : χ (relative_differential_annulus_bound c 𝓜 𝓜.dl) * χ (smooth_coordinate_frame_1 c 𝓜) = 1 := by
      rw [← map_mul, smooth_coordinate_frame_1, IsUnit.mul_val_inv, map_one]
    have h2 : χ ((𝓜.el f).eval₂ (relative_differential_annulus_bound c 𝓜) (exists_aeval_compatible_specialization c 𝓜)) = eval_nested_mv_polynomial (τ ∘ c) T 𝓜.dl * v f := by
      rw [Polynomial.hom_eval₂, hθ, h_mem_1440]
      exact (wed_100 f).symm
    have h3 : χ (relative_differential_annulus_bound c 𝓜 𝓜.dl) = eval_nested_mv_polynomial (τ ∘ c) T 𝓜.dl := by rw [← h_mem_1440]; rfl
    show χ (gen c 𝓜 f) = v f
    rw [gen, map_mul, h2, ← h3, ← mul_assoc, mul_comm (χ (smooth_coordinate_frame_1 c 𝓜)), h1, one_mul]

end Fintype
end prime_polynomial_data

theorem polynomial_specialization_bound_5 : uniform_algebra_model_existence := by
  intro γ Φ B _ _ s 𝓜
  refine ⟨prime_polynomial_data.polynomial_index_count 𝓜, 𝓜.W.natDegree, fun I h_le_5751 Λ _ c hc => ?_⟩
  exact ⟨prime_polynomial_data.SmoothCoordinateFrame c 𝓜, inferInstance, inferInstance, prime_polynomial_data.smooth_generator_frames c 𝓜 h_le_5751 hc,
    prime_polynomial_data.smooth_frame_algebra_condition c 𝓜 h_le_5751 hc⟩

end w_arith.V.ArithmeticReduction
