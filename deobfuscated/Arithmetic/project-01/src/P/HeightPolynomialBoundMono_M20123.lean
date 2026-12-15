module
public import P.ExistsGeometricBoundOfGenerators_M09459
public import P.MapEvalNestedMvPolynomial_M23190
public import P.ExistsEmbeddingTranscendentalImage_M66545
public import P.HeightZero_M11140

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial NumberField AbcStatement_1 w_arith.V.EffectiveForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst section_frame_intermediate_field_condition)
open Fintype (card)
open ArithmeticPolynomials_8 CoprimeHeightEstimates
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (intermediate_number_field_generator_bound.ht_nonneg_of_number_field)

namespace MonicFamilies

theorem square_le_monotone_majorant {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold power_growth_bound
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

theorem exists_iterated_growth_bound {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (g : ℕ) :
    G (G (G (G g))) * (1 + G g * G g) ≤ G' g ∧ G (G (G g)) ≤ G' g ∧ G g ≤ G' g := by
  have hsq := square_le_monotone_majorant h.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have hmono := h.1.1
  have h_loc_102 := h.2 g
  have ist_101 : G g ≤ G (G g) := hle _
  have ite_101 : G (G g) ≤ G (G (G g)) := hle _
  have fou_104 : G (G (G g)) ≤ G (G (G (G g))) := hle _
  have ite_102 : G (G (G (G g))) * (1 + G g * G g) ≤ G (G (G (G (G g)))) := by
    refine le_trans ?_ (hsq _)
    have : 1 + G g * G g ≤ G (G (G (G g))) + 2 := by nlinarith [hsq (G g)]
    nlinarith
  have chain : ∀ n, G (G (G (G (G g)))) ≤ G^[n + 5] g := by
    intro n
    induction n with
    | zero => simp [Function.iterate_succ_apply']
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, Function.iterate_succ_apply']
      exact ih.trans (hle _)
  have h4 := chain 4
  refine ⟨le_trans ite_102 (h4.trans h_loc_102), le_trans (fou_104.trans (le_trans ?_ ite_102)) (h4.trans h_loc_102),
    le_trans ist_101 (le_trans ite_101 (le_trans ?_ ite_102) |>.trans (h4.trans h_loc_102))⟩
  · nlinarith
  · nlinarith

theorem height_polynomial_bound_mono {γ : Type} {n n' : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : height_polynomial_bound n P) (hn : n ≤ n') :
    height_polynomial_bound n' P :=
  ⟨h.1.trans hn, fun k => bombieri_lang_height_conjecture_1.effective_form_bound_mono hn (h.2 k)⟩

theorem height_polynomial_bound_derivative {γ : Type} {n : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : height_polynomial_bound n P) :
    height_polynomial_bound (2 * n) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ n
  · have hC : Bounded_1 n (MvPolynomial.C ((k : ℤ) + 1) : MvPolynomial γ ℤ) :=
      bombieri_lang_height_conjecture_1.bounded_int_const (by
        have : k + 1 < 2 ^ n := Nat.lt_two_pow_self.trans_le' hk |>.trans_le le_rfl
        omega)
    have := bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (h.2 (k + 1)) hC
    rw [two_mul]
    convert this using 1
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.1; omega), zero_mul]
    exact bombieri_lang_height_conjecture_1.bounded_zero_1 _

theorem eval_of_nested_relation {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_monic_17 : W.Monic) (h_ne_zero_699 : eval_polynomial_mv_polynomial c T ϑ W = 0)
    (stable_subspace_of_commuting_span : w_arith.V.ParametricPolynomialPresentation.nested_polynomial_relation c T ϑ W) : eval_polynomial_mv_polynomial c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have polynomial_condition_6 : W = 1 := h_monic_17.natDegree_eq_zero.1 (by omega)
    subst polynomial_condition_6
    simp [eval_polynomial_mv_polynomial] at h_ne_zero_699
  have := stable_subspace_of_commuting_span _ (Polynomial.degree_derivative_lt h_monic_17.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, h_monic_17.coeff_natDegree, one_mul] at this
  simp only [eval_nested_mv_polynomial, map_add, map_natCast, map_one] at this
  norm_cast at this

theorem bounded_of_rename_injective {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {Q : MvPolynomial σ ℤ}
    (h : Bounded_1 g (rename f Q)) : Bounded_1 g Q :=
  bombieri_lang_height_conjecture_1.bounded_of_coeff_reindex (Finsupp.mapDomain f) (Finsupp.mapDomain_injective hf)
    (fun b => (coeff_rename_mapDomain f hf Q b).symm) (fun b => by rw [Finsupp.degree_mapDomain]) h

theorem eval_nested_of_is_unit {γ ι S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : IsUnit (eval_polynomial_mv_polynomial c t θ B)) :
    eval_polynomial_mv_polynomial c t θ (cyc_100 B A f) = eval_polynomial_mv_polynomial c t θ B ^ f.totalDegree *
      aeval (fun l => eval_polynomial_mv_polynomial c t θ (A l) * Ring.inverse (eval_polynomial_mv_polynomial c t θ B)) f := by
  set b := eval_polynomial_mv_polynomial c t θ B
  have hbv : b * Ring.inverse b = 1 := Ring.mul_inverse_cancel _ hB
  simp only [cyc_100, eval_polynomial_mv_polynomial, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [eval_nested_mv_polynomial, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ α.support, α i = α.degree := rfl
  rw [exists_weighted_homogeneous_monic_relation]
  have key : b ^ f.totalDegree * Ring.inverse b ^ α.degree = b ^ (f.totalDegree - α.degree) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow, hbv, one_pow, mul_one]
  change _ * b ^ (f.totalDegree - α.degree) = _
  rw [← key]
  ring

theorem integrality_of_form_height_bound (blo_104 : arithmetic_polynomial_condition_41) (hS : form_height_bound) (hP : bounded_coordinates_or_integral_monomials) : exponential_arithmetic_degree_bound_1 := by
  intro h_loc_8440 a G G' exists_square_parameter_configuration h_loc_11784 h_loc_5202 h_loc_8050 hInv σ _ _ r 𝓛 g x V A ρ ha hρ hsize h_loc_14065 t
  let z₀ : w_arith.V.FieldValuedPoint ℚ ℚ := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  have com_102 : z₀.val ∘ 𝓛.c = 𝓛.c := funext fun k => by simp [w_arith.V.FieldValuedPoint.val, z₀]
  have het := blo_104 σ r 𝓛 x V A h_loc_14065
  obtain ⟨K', _, _, x', z', -, hF, hx', house_zero_2, hind, -⟩ := h_loc_8440 ℚ ℚ 𝓛.γ (σ ⊕ Fin r) z₀ 𝓛.c
    (Finset.univ.map (exists_embedding_transcendental_image 𝓛)) (presentation_relation 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [com_102]; exact het)
  set T := Finset.univ.map (exists_embedding_transcendental_image 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [w_arith.V.FieldValuedPoint.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : ℚ, algebraMap ℚ K' q ∈ z'.A ∧ z'.val (algebraMap ℚ K' q) = q := fun q => by
    have := hF q trivial; simpa [w_arith.V.FieldValuedPoint.val, z₀] using this
  let add_le_pow_add_succ : ℚ → z'.A := fun q => ⟨algebraMap ℚ K' q, (hq q).1⟩
  have hlo_100 : ∀ q, z'.φ (add_le_pow_add_succ q) = q := fun q => by rw [hφ]; exact (hq q).2
  have h_loc_3606 : polynomial_coordinate_family_condition T (fun i => subst 𝓛.c (presentation_relation 𝓛 i)) x' := by
    refine specialize_nested_polynomial z'.A z'.φ 𝓛.c (add_le_pow_add_succ ∘ 𝓛.c) (fun k => rfl) (fun k => hlo_100 _) T (presentation_relation 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← eval_nested_algebra_map]
    exact house_zero_2 i hi
  have h_loc_15290 : AlgebraicIndependent ℚ (x' ∘ exists_embedding_transcendental_image 𝓛) :=
    hind.comp (fun j => ⟨exists_embedding_transcendental_image 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (exists_embedding_transcendental_image 𝓛).injective (congrArg Subtype.val h))
  have h_loc_8005 : ∀ i, Bounded_1 g (presentation_relation 𝓛 i) := by
    rintro (i | i)
    · exact bombieri_lang_height_conjecture_1.bounded_rename_of_le (hsize.2.1 i) _
    · exact hsize.2.2 i
  obtain ⟨γ', _, c', j, θ, W, B, A', h_arg_13658, hθ, h_le_6269, h_loc_7283, h_loc_23078, h_monic_17, hgen⟩ := h_loc_8050 g 𝓛.s ℚ K' 𝓛.γ (σ ⊕ Fin r) 𝓛.c
    (exists_embedding_transcendental_image 𝓛) (presentation_relation 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 h_loc_8005 h_loc_3606 h_loc_15290
  obtain ⟨h_ne_zero_699, stable_subspace_of_commuting_span, hB0, hAx⟩ := hgen
  set h_loc_19482 := eval_nested_mv_polynomial (algebraMap ℚ K' ∘ c') x' θ with h_loc_5316
  set ϑ : ℚ := eval_nested_mv_polynomial c' x θ with theta_pos_1
  let isa_101 : γ' → z'.A := fun k => add_le_pow_add_succ (c' k)
  let h_loc_19737 : z'.A := eval_nested_mv_polynomial isa_101 xA θ
  have hsub : ∀ P, ((eval_polynomial_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 P : z'.A) : K') =
      eval_polynomial_mv_polynomial (algebraMap ℚ K' ∘ c') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 P := fun P => by
    have h1 := derivation_eval_nested_polynomial z'.A.subtype isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 P
    have h2 := map_eval_nested_mv_polynomial z'.A.subtype isa_101 xA θ
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2]; rfl
  have h_loc_24499 : z'.φ ∘ isa_101 = c' := funext fun k => hlo_100 _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (eval_polynomial_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 P) = eval_polynomial_mv_polynomial c' t ϑ P := fun P => by
    rw [derivation_eval_nested_polynomial, map_eval_nested_mv_polynomial, h_loc_24499, ← Function.comp_assoc, hxφ]; rfl
  have h_loc_1807 : ∀ P, eval_polynomial_mv_polynomial (algebraMap ℚ K' ∘ c') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 P = 0 → eval_polynomial_mv_polynomial c' t ϑ P = 0 := by
    intro P h
    have : eval_polynomial_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have h_loc_11024 : ∀ l, eval_polynomial_mv_polynomial c' t ϑ B * x l = eval_polynomial_mv_polynomial c' t ϑ (A' l) := fun l => by
    have : eval_polynomial_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 B * xA l = eval_polynomial_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 (A' l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact hAx l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have h_loc_70 : eval_polynomial_mv_polynomial c' t ϑ W = 0 := h_loc_1807 W h_ne_zero_699
  have h_loc_7843 : ∀ q, ((eval_nested_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) q : z'.A) : K') = eval_nested_mv_polynomial (algebraMap ℚ K' ∘ c') (x' ∘ exists_embedding_transcendental_image 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, map_eval_nested_mv_polynomial]; rfl
  have h_loc_8587 : ∀ q, z'.φ (eval_nested_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) q) = eval_nested_mv_polynomial c' t q := fun q => by
    rw [map_eval_nested_mv_polynomial, h_loc_24499, ← Function.comp_assoc, hxφ]; rfl
  have h_le_2133 : 1 ≤ 𝓛.height_1 := by
    unfold PointedFieldExtension.height_1
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => intermediate_number_field_generator_bound.ht_nonneg_of_number_field (𝓛.c k)
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * 𝓛.height_1 := h_arg_13658.2.2
  have hsum' : 1 + ∑ k, ht (c' k) ≤ (1 + G g * G g) * 𝓛.height_1 := by
    have h1 : ∑ k, ht (c' k) ≤ card γ' * (G g * 𝓛.height_1) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => hc' k
    have hcard : (card γ' : ℝ) ≤ G g := by exact_mod_cast h_arg_13658.2.1
    have h0 : (0 : ℝ) ≤ G g * 𝓛.height_1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have hb := exists_iterated_growth_bound exists_square_parameter_configuration g
  have hmono := exists_square_parameter_configuration.1.1
  have hrel : ∀ n b, G g ≤ n → n ≤ G (G g) → height_polynomial_bound n b →
      eval_polynomial_mv_polynomial (algebraMap ℚ K' ∘ c') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 b ≠ 0 →
      eval_polynomial_mv_polynomial c' t ϑ b = 0 → bounded_field_coordinates (G' g) (G' g * 𝓛.height_1) t := by
    intro n b hn1 hn2 hb' eva_108 hz
    obtain ⟨q, b'', hqb, -, tan_101, h_loc_5649⟩ := hInv n K' γ' (Fin 𝓛.s) _ _ h_loc_19482 W b h_monic_17 (height_polynomial_bound_mono h_le_6269 hn1) hb'
      h_ne_zero_699 stable_subspace_of_commuting_span eva_108
    have hqt : eval_nested_mv_polynomial c' t q = 0 := by
      have e1 : eval_nested_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) q = eval_polynomial_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 b'' * eval_polynomial_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 b :=
        Subtype.ext (by push_cast; rw [h_loc_7843, hsub, hsub]; exact h_loc_5649)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, h_loc_8587] at e2
    obtain ⟨H, h0, hd, hc, hz'⟩ := bounded_specialization_ne_zero h_loc_11784 c' hqb tan_101 hqt
    have h_le_7775 : G (G n) ≤ G (G (G (G g))) := hmono (hmono hn2)
    refine ⟨H, h0, hd.trans ((hmono hn2).trans hb.2.1), fun α => (hc α).trans ?_, hz'⟩
    calc (G (G n) : ℝ) * (1 + ∑ k, ht (c' k)) ≤ G (G (G (G g))) * ((1 + G g * G g) * 𝓛.height_1) :=
          mul_le_mul (by exact_mod_cast h_le_7775) hsum'
            (by have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => intermediate_number_field_generator_bound.ht_nonneg_of_number_field (c' k); linarith)
            (by positivity)
      _ = ((G (G (G (G g))) * (1 + G g * G g) : ℕ) : ℝ) * 𝓛.height_1 := by push_cast; ring
      _ ≤ G' g * 𝓛.height_1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hb.1) (by linarith)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap ℚ K').injective
  have h_loc_23294 := square_le_monotone_majorant exists_square_parameter_configuration.1 (G g)
  have h_le_7478 : g ≤ G g := by nlinarith [square_le_monotone_majorant exists_square_parameter_configuration.1 g]
  by_cases h_mem_1702 : eval_polynomial_mv_polynomial c' t ϑ B = 0
  · exact Or.inl (hrel (G g) B le_rfl (by nlinarith) h_loc_7283 hB0 h_mem_1702)
  by_cases h_loc_23649 : eval_polynomial_mv_polynomial c' t ϑ (Polynomial.derivative W) = 0
  · exact Or.inl (hrel (2 * G g) _ (by omega) (by nlinarith) (height_polynomial_bound_derivative h_le_6269)
      (eval_of_nested_relation _ _ _ h_monic_17 h_ne_zero_699 stable_subspace_of_commuting_span) h_loc_23649)
  right
  have h_loc_18213 : MonicPolynomialSystem.exists_geometric_bound_of_generators ⟨W, B, A', h_monic_17⟩ c' t ϑ = x :=
    funext fun l => by rw [MonicPolynomialSystem.exists_geometric_bound_of_generators, ← h_loc_11024 l, mul_div_cancel_left₀ _ h_mem_1702]
  have h_loc_21028 : ∀ i, Bounded_1 g (ρ i) := fun i => bounded_of_rename_injective Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : MonicPolynomialSystem.Regular_1 ⟨W, B, A', h_monic_17⟩ c' t ϑ := ⟨h_loc_70, h_loc_23649, fun l => by rw [h_loc_18213]; exact h_loc_14065.ne_zero l⟩
  have h_loc_25062 : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := house_zero_2 (.inr i) (by simp [hT, exists_embedding_transcendental_image])
    simpa [presentation_relation, hρ i, aeval_rename] using this
  refine ⟨γ', inferInstance, ⟨W, B, A', h_monic_17⟩, c', ϑ, ⟨h_arg_13658.2.1.trans hb.2.2, height_polynomial_bound_mono h_le_6269 hb.2.2,
    height_polynomial_bound_mono h_loc_7283 hb.2.2, fun l => height_polynomial_bound_mono (h_loc_23078 l) hb.2.2,
    fun i => bombieri_lang_height_conjecture_1.effective_form_bound_mono (le_trans h_le_7478 hb.2.2) (h_loc_21028 i)⟩, fun k => (hc' k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2.2) (by linarith)),
    monic_system_specialization _ ρ c' 𝓛.e x' h_loc_19482 h_loc_15290 stable_subspace_of_commuting_span h_ne_zero_699 hB0 hAx h_loc_25062, hreg, h_loc_18213,
    ⟨θ, 1, bombieri_lang_height_conjecture_1.effective_form_bound_mono hb.2.2 hθ, ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by
      simp [ϑ, eval_nested_mv_polynomial, aeval_def]⟩, ?_, ?_⟩
  · refine hS σ r 𝓛 x V A γ' ⟨W, B, A', h_monic_17⟩ c' j ϑ h_arg_13658.1 h_loc_14065 hreg h_loc_18213 ?_
    intro S _ _ t' θ h_loc_7050 h_ne_zero_1238
    let A₂ : γ' ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B * Polynomial.C (X (.inl k))) A'
    have h_loc_23224 : (fun l => eval_polynomial_mv_polynomial (algebraMap ℚ K' ∘ c') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 (A₂ l) /
        eval_polynomial_mv_polynomial (algebraMap ℚ K' ∘ c') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 B) = Sum.elim (algebraMap ℚ K' ∘ c') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, eval_polynomial_mv_polynomial, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hB0 ⊢
        rw [mul_div_cancel_left₀ _ hB0]; simp [eval_nested_mv_polynomial]
      · simp only [A₂, Sum.elim_inr]; rw [← hAx l, mul_div_cancel_left₀ _ hB0]
    have h_loc_1462 : (fun l => eval_polynomial_mv_polynomial (algebraMap ℚ S ∘ c') t' θ (A₂ l) *
        Ring.inverse (eval_polynomial_mv_polynomial (algebraMap ℚ S ∘ c') t' θ B)) = Sum.elim (algebraMap ℚ S ∘ c')
          (fun l => eval_polynomial_mv_polynomial (algebraMap ℚ S ∘ c') t' θ (A' l) *
            Ring.inverse (eval_polynomial_mv_polynomial (algebraMap ℚ S ∘ c') t' θ B)) := by
      funext l
      rcases l with k | l
      · have wed_100 := Ring.mul_inverse_cancel _ h_ne_zero_1238
        simp only [A₂, Sum.elim_inl, eval_polynomial_mv_polynomial, Polynomial.eval₂_mul, Polynomial.eval₂_C] at wed_100 ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B), mul_assoc, wed_100, mul_one]; simp [eval_nested_mv_polynomial]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (exists_embedding_transcendental_image 𝓛)
      · exact Or.inr hi
      left
      have h_mem_2404 : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have eq_zero_of_rat_mul_integral : aeval (Sum.elim (algebraMap ℚ K' ∘ c') x') (rename (Sum.map j id) (presentation_relation 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap ℚ K' ∘ c') x' ∘ Sum.map j id = Sum.elim (algebraMap ℚ K' ∘ 𝓛.c) x' := by
          funext l; rcases l with k | l
          · simp [← h_arg_13658.1]
          · rfl
        rw [heq]; exact house_zero_2 i h_mem_2404
      have hgen : eval_polynomial_mv_polynomial (algebraMap ℚ K' ∘ c') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482
          (cyc_100 B A₂ (rename (Sum.map j id) (presentation_relation 𝓛 i))) = 0 := by
        rw [cyclotomic_eval_eq_aeval _ _ _ _ _ _ hB0, h_loc_23224, eq_zero_of_rat_mul_integral, mul_zero]
      have h := parametric_polynomial_presentation_criterion c' h_loc_15290 h_monic_17 stable_subspace_of_commuting_span h_ne_zero_699 hgen t' θ h_loc_7050
      rw [eval_nested_of_is_unit _ _ _ _ _ _ h_ne_zero_1238, h_loc_1462] at h
      exact (h_ne_zero_1238.pow _).mul_right_eq_zero.1 h
    · have hgen : eval_polynomial_mv_polynomial (algebraMap ℚ K' ∘ c') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482
          (A' (exists_embedding_transcendental_image 𝓛 i) - B * Polynomial.C (X (.inr i))) = 0 := by
        have := hAx (exists_embedding_transcendental_image 𝓛 i)
        simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [eval_nested_mv_polynomial]
      have h := parametric_polynomial_presentation_criterion c' h_loc_15290 h_monic_17 stable_subspace_of_commuting_span h_ne_zero_699 hgen t' θ h_loc_7050
      simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have wed_100 := Ring.mul_inverse_cancel _ h_ne_zero_1238
      simp only [eval_polynomial_mv_polynomial] at wed_100 ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, wed_100, one_mul]
      simp [eval_nested_mv_polynomial]
  · intro E _ _ z t₀ h_loc_18741 h hz h_arg_1361 h_loc_16935
    exact hP a G G' exists_square_parameter_configuration h_loc_11784 hInv γ' σ K' 𝓛.s r g ⟨W, B, A', h_monic_17⟩ ρ c' (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 t ϑ 𝓛.height_1
      ha ⟨h_arg_13658.2.1, h_le_6269, h_loc_7283, h_loc_23078, fun i => bombieri_lang_height_conjecture_1.effective_form_bound_mono h_le_7478 (h_loc_21028 i)⟩ h_le_2133 hc' h_loc_15290
      h_ne_zero_699 stable_subspace_of_commuting_span hreg E z t₀ h_loc_18741 h hz h_arg_1361 h_loc_16935

end MonicFamilies
end w_arith.V.CoprimeSumHypotheses
