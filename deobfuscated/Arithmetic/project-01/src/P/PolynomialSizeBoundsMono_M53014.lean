import P.BoundedMonicPresentation_M03113
import P.NestedEvalEqAevalSubst_M90787
import P.HeightPolynomialBoundMono_M20123

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.CoprimeSumHypotheses.CoprimeHeightEstimates
open w_arith.V.CoprimeSumHypotheses.ArithmeticPolynomials_8 w_arith.V.CoprimeSumHypotheses.MonicFamilies
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.RelativeForm_1 (EtaleSolution height_1)
open Fintype (card)

namespace analytic_image_condition_3

theorem eval_nested_rename_left_2 {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_nested_mv_polynomial c t (rename (Sum.map Sum.inl id) q) = eval_nested_mv_polynomial (c ∘ Sum.inl) t q := by
  simp only [eval_nested_mv_polynomial, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext l
  rcases l with k | k <;> rfl

theorem eval_nested_rename_1 {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_polynomial_mv_polynomial c t θ (P.map (rename (Sum.map Sum.inl id)).toRingHom) = eval_polynomial_mv_polynomial (c ∘ Sum.inl) t θ P := by
  have h : (eval_nested_mv_polynomial c t).comp (rename (Sum.map Sum.inl id) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] _).toRingHom =
      eval_nested_mv_polynomial (c ∘ Sum.inl) t :=
    RingHom.ext fun q => eval_nested_rename_left_2 c t q
  simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_map, h]

theorem height_polynomial_bound_rename {σ τ : Type} {n : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (f : σ → τ)
    (h : height_polynomial_bound n P) : height_polynomial_bound n (P.map (rename f).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans h.1, fun k => by
    rw [Polynomial.coeff_map]; exact bombieri_lang_height_conjecture_1.bounded_rename_of_le (h.2 k) f⟩

theorem arithmetic_tuple_bound_mono {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : bounded_field_coordinates e r t) (he : e ≤ e') (hr : r ≤ r') : bounded_field_coordinates e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

theorem polynomial_size_bounds_mono_2 {γ σ : Type} [Fintype γ] {s r n n' : ℕ} {𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (h : 𝒮.Pol_100 ρ n) (hn : n ≤ n') : 𝒮.Pol_100 ρ n' :=
  ⟨h.1.trans hn, height_polynomial_bound_mono h.2.1 hn, height_polynomial_bound_mono h.2.2.1 hn, fun l => height_polynomial_bound_mono (h.2.2.2.1 l) hn,
    fun i => bombieri_lang_height_conjecture_1.effective_form_bound_mono hn (h.2.2.2.2 i)⟩

theorem iterate_majorant_sq_le {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (g i : ℕ) : (G^[i] g + 2) ^ 2 ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  exact square_le_monotone_majorant hG _

theorem iterate_mono_of_prime_power_window {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] g ≤ G^[j] g :=
  (monotone_nat_of_le_succ (f := fun i => G^[i] g) fun n => by nlinarith [iterate_majorant_sq_le hG g n]) h

theorem iterate_mul_iterate_le_succ {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (g : ℕ) {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    G^[i] g * G^[j] g ≤ G^[k + 1] g := by
  have h1 := iterate_mono_of_prime_power_window hG g hi
  have h2 := iterate_mono_of_prime_power_window hG g hj
  have h3 := iterate_majorant_sq_le hG g k
  nlinarith [Nat.mul_le_mul h1 h2]

theorem mul_add_le_of_product_bound {p q U h k : ℝ} (hp : 0 ≤ p) (hq : 1 ≤ q) (hpq : p * q ≤ U) (hh : 1 ≤ h) (hk : 0 ≤ k) :
    p * (q * h + k) ≤ U * (h + k) := by
  have e1 : p * k ≤ p * q * k := by nlinarith [mul_le_mul_of_nonneg_left hq hp]
  have e2 : p * q * (h + k) ≤ U * (h + k) := mul_le_mul_of_nonneg_right hpq (by linarith)
  nlinarith

end analytic_image_condition_3

open analytic_image_condition_3

theorem number_field_polynomial_bound_49 : number_field_height_condition_15 := by
  intro h_mem_389 h_mem_1776 h_mem_710 hV blo_104 hS h_arg_12498 h_arg_3054 h_arg_10792 h_loc_8440 a G G' exists_square_parameter_configuration h_loc_11784 _ h_loc_8050 hInv hFH F _ _ σ _ _ r 𝓛 c₀ g x V A ρ ha
    hρ hsize h_loc_14065 t
  have hG := exists_square_parameter_configuration.1
  let z₀ : w_arith.V.FieldValuedPoint F F := ⟨⊤, (⊤ : Subring F).subtype⟩
  have com_102 : z₀.val ∘ c₀ = c₀ := funext fun k => by simp [w_arith.V.FieldValuedPoint.val, z₀]
  have het := blo_104 F σ r 𝓛 c₀ x V A h_loc_14065
  obtain ⟨K', _, _, x', z', -, hF, hx', house_zero_2, hind, -⟩ := h_loc_8440 F F 𝓛.γ (σ ⊕ Fin r) z₀ c₀
    (Finset.univ.map (exists_embedding_transcendental_image 𝓛)) (presentation_relation 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [com_102]; exact het)
  set T := Finset.univ.map (exists_embedding_transcendental_image 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [w_arith.V.FieldValuedPoint.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : F, algebraMap F K' q ∈ z'.A ∧ z'.val (algebraMap F K' q) = q := fun q => by
    have := hF q trivial; simpa [w_arith.V.FieldValuedPoint.val, z₀] using this
  let add_le_pow_add_succ : F → z'.A := fun q => ⟨algebraMap F K' q, (hq q).1⟩
  have hlo_100 : ∀ q, z'.φ (add_le_pow_add_succ q) = q := fun q => by rw [hφ]; exact (hq q).2
  have h_loc_3606 : polynomial_coordinate_family_condition T (fun i => subst c₀ (presentation_relation 𝓛 i)) x' := by
    refine h_mem_1776 F 𝓛.γ (σ ⊕ Fin r) K' z'.A z'.φ c₀ (add_le_pow_add_succ ∘ c₀) (fun k => rfl) (fun k => hlo_100 _) T (presentation_relation 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← has_common_zero_1.nested_eval_eq_aeval_subst]
    exact house_zero_2 i hi
  have h_loc_15290 : AlgebraicIndependent F (x' ∘ exists_embedding_transcendental_image 𝓛) :=
    hind.comp (fun j => ⟨exists_embedding_transcendental_image 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (exists_embedding_transcendental_image 𝓛).injective (congrArg Subtype.val h))
  have h_loc_8005 : ∀ i, Bounded_1 g (presentation_relation 𝓛 i) := by
    rintro (i | i)
    · exact bombieri_lang_height_conjecture_1.bounded_rename_of_le (hsize.2.1 i) _
    · exact hsize.2.2 i
  have hsa : 𝓛.s ≤ a := by
    have := Fintype.card_le_of_embedding 𝓛.e
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨γ', _, c', j, θ, W, B, A', h_arg_13658, hθ, h_le_6269, h_loc_7283, h_loc_23078, h_monic_17, hgen⟩ := h_loc_8050 g 𝓛.s F K' 𝓛.γ (σ ⊕ Fin r) c₀
    (exists_embedding_transcendental_image 𝓛) (presentation_relation 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 h_loc_8005 h_loc_3606 h_loc_15290
  obtain ⟨h_ne_zero_699, stable_subspace_of_commuting_span, hB0, hAx⟩ := hgen
  set h_loc_19482 := eval_nested_mv_polynomial (algebraMap F K' ∘ c') x' θ with h_loc_5316
  have h_le_2133 : 1 ≤ height_1 c₀ := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => EffectiveHeightBounds.exponential_integrability_inequality.intermediate_number_field_generator_bound.ht_nonneg_of_number_field (c₀ k)
    simp only [height_1]
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * height_1 c₀ := h_arg_13658.2.2
  have h_le_7478 : g ≤ G g := by nlinarith [square_le_monotone_majorant hG g]
  have h_le_5345 : 1 ≤ G g := by nlinarith [square_le_monotone_majorant hG g]
  have hH : 1 ≤ (G g : ℝ) * height_1 c₀ := by
    have : (1 : ℝ) ≤ G g := by exact_mod_cast h_le_5345
    nlinarith
  obtain ⟨δ, _, d, W₁, h_arg_3480, hδ, h_arg_3733, hd, h_arg_14750, h_loc_17703, over_object⟩ := h_arg_12498 a G hG h_loc_11784 hFH F K' γ' 𝓛.s (G g) c'
    (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 W (G g * height_1 c₀) hsa h_arg_13658.2.1 h_monic_17 h_le_6269 hH hc' h_loc_15290 h_ne_zero_699 stable_subspace_of_commuting_span
  set c'' : γ' ⊕ δ → F := Sum.elim c' d with combined_constant_le
  set B₁ := B.map (rename (Sum.map Sum.inl id) : MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] _).toRingHom with hB₁
  set A₁ := fun l => (A' l).map (rename (Sum.map Sum.inl id) :
    MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ).toRingHom with hA₁
  set θ₁ : MvPolynomial ((γ' ⊕ δ) ⊕ (σ ⊕ Fin r)) ℤ := rename (Sum.map Sum.inl id) θ with hθ₁
  have h_loc_16562 : eval_nested_mv_polynomial (algebraMap F K' ∘ c'') x' θ₁ = h_loc_19482 := by
    rw [hθ₁, eval_nested_rename_left_2]; rfl
  have h_ne_zero_437 : eval_polynomial_mv_polynomial (algebraMap F K' ∘ c'') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 B₁ ≠ 0 := by
    rw [hB₁, eval_nested_rename_1]; exact hB0
  have h_loc_3729 : ∀ l, eval_polynomial_mv_polynomial (algebraMap F K' ∘ c'') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 B₁ * x' l =
      eval_polynomial_mv_polynomial (algebraMap F K' ∘ c'') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 (A₁ l) := fun l => by
    rw [hB₁, hA₁, eval_nested_rename_1, eval_nested_rename_1]; exact hAx l
  set ϑ : F := eval_nested_mv_polynomial c'' x θ₁ with theta_pos_1
  let isa_101 : γ' ⊕ δ → z'.A := fun k => add_le_pow_add_succ (c'' k)
  let h_loc_19737 : z'.A := eval_nested_mv_polynomial isa_101 xA θ₁
  have hsub : ∀ P, ((eval_polynomial_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 P : z'.A) : K') =
      eval_polynomial_mv_polynomial (algebraMap F K' ∘ c'') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 P := fun P => by
    have h1 := derivation_eval_nested_polynomial z'.A.subtype isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 P
    have h2 := map_eval_nested_mv_polynomial z'.A.subtype isa_101 xA θ₁
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2, ← h_loc_16562]; rfl
  have h_loc_24499 : z'.φ ∘ isa_101 = c'' := funext fun k => hlo_100 _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (eval_polynomial_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 P) = eval_polynomial_mv_polynomial c'' t ϑ P := fun P => by
    rw [derivation_eval_nested_polynomial, map_eval_nested_mv_polynomial, h_loc_24499, ← Function.comp_assoc, hxφ]; rfl
  have h_loc_1807 : ∀ P, eval_polynomial_mv_polynomial (algebraMap F K' ∘ c'') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 P = 0 → eval_polynomial_mv_polynomial c'' t ϑ P = 0 := by
    intro P h
    have : eval_polynomial_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have h_loc_11024 : ∀ l, eval_polynomial_mv_polynomial c'' t ϑ B₁ * x l = eval_polynomial_mv_polynomial c'' t ϑ (A₁ l) := fun l => by
    have : eval_polynomial_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 B₁ * xA l = eval_polynomial_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 (A₁ l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact h_loc_3729 l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have h_loc_70 : eval_polynomial_mv_polynomial c'' t ϑ W₁ = 0 := h_loc_1807 W₁ h_arg_14750
  have h_loc_7843 : ∀ q, ((eval_nested_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) q : z'.A) : K') = eval_nested_mv_polynomial (algebraMap F K' ∘ c'') (x' ∘ exists_embedding_transcendental_image 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, map_eval_nested_mv_polynomial]; rfl
  have h_loc_8587 : ∀ q, z'.φ (eval_nested_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) q) = eval_nested_mv_polynomial c'' t q := fun q => by
    rw [map_eval_nested_mv_polynomial, h_loc_24499, ← Function.comp_assoc, hxφ]; rfl
  have h12 : G g ≤ G (G g) := iterate_mono_of_prime_power_window hG g (i := 1) (j := 2) (by norm_num)
  have h23 : (G (G g) + 2) ^ 2 ≤ G^[3] g := iterate_majorant_sq_le hG g 2
  have h2n : 2 * G (G g) ≤ G^[3] g := by nlinarith
  have h_le_10 : card (γ' ⊕ δ) ≤ G^[3] g := by
    rw [Fintype.card_sum]
    have : card γ' ≤ G g := h_arg_13658.2.1
    nlinarith
  have h_mem_1800 : ∀ k, ht (c'' k) ≤ G^[5] g * height_1 c₀ := by
    have h_lt_190 : G g ≤ G^[5] g := iterate_mono_of_prime_power_window hG g (i := 1) (j := 5) (by norm_num)
    have h_le_2079 : G^[3] (G g) * G g ≤ G^[5] g := iterate_mul_iterate_le_succ hG g (i := 4) (j := 1) (k := 4) (by norm_num)
      (by norm_num)
    rintro (k | k)
    · calc ht (c'' (.inl k)) = ht (c' k) := rfl
        _ ≤ G g * height_1 c₀ := hc' k
        _ ≤ G^[5] g * height_1 c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast h_lt_190) (by linarith)
    · calc ht (c'' (.inr k)) = ht (d k) := rfl
        _ ≤ G^[3] (G g) * (G g * height_1 c₀) := hd k
        _ = ((G^[3] (G g) * G g : ℕ) : ℝ) * height_1 c₀ := by push_cast; ring
        _ ≤ G^[5] g * height_1 c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_2079) (by linarith)
  have hsum : 1 + ∑ k, ht (c'' k) ≤ ((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * height_1 c₀ := by
    have h1 : ∑ k, ht (c'' k) ≤ card (γ' ⊕ δ) * (G^[5] g * height_1 c₀) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => h_mem_1800 k
    have hcard : (card (γ' ⊕ δ) : ℝ) ≤ G^[3] g := by exact_mod_cast h_le_10
    have h0 : (0 : ℝ) ≤ G^[5] g * height_1 c₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have h_loc_102 : G^[9] g ≤ G' g := exists_square_parameter_configuration.2 g
  have h_le_6609 : G^[7] g ≤ G^[9] g := iterate_mono_of_prime_power_window hG g (by norm_num)
  have hrel : ∀ b, height_polynomial_bound (2 * G (G g)) b → eval_polynomial_mv_polynomial (algebraMap F K' ∘ c'') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 b ≠ 0 →
      eval_polynomial_mv_polynomial c'' t ϑ b = 0 → bounded_field_coordinates (G' g) (G' g * height_1 c₀) t := by
    intro b hb' eva_108 hz
    obtain ⟨q, b'', hqb, -, tan_101, h_loc_5649⟩ := hInv (2 * G (G g)) K' (γ' ⊕ δ) (Fin 𝓛.s) _ _ h_loc_19482 W₁ b h_arg_3480
      (height_polynomial_bound_mono h_arg_3733 (by omega)) hb' h_arg_14750 h_loc_17703 eva_108
    have hqt : eval_nested_mv_polynomial c'' t q = 0 := by
      have e1 : eval_nested_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) q = eval_polynomial_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 b'' * eval_polynomial_mv_polynomial isa_101 (xA ∘ exists_embedding_transcendental_image 𝓛) h_loc_19737 b :=
        Subtype.ext (by push_cast; rw [h_loc_7843, hsub, hsub]; exact h_loc_5649)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, h_loc_8587] at e2
    have hR := h_mem_710 G h_loc_11784 F (γ' ⊕ δ) K' 𝓛.s _ c'' (x' ∘ exists_embedding_transcendental_image 𝓛) q t hqb tan_101 hqt
    have h_le_4618 : G (2 * G (G g)) ≤ G^[4] g := hG.1 h2n
    have h_loc_18914 : G (G (2 * G (G g))) ≤ G^[5] g := hG.1 h_le_4618
    have h_le_2910 : G^[3] g * G^[5] g ≤ G^[6] g := iterate_mul_iterate_le_succ hG g (by norm_num) (by norm_num)
    have h_le_210 : G^[5] g ≤ G^[6] g := iterate_mono_of_prime_power_window hG g (by norm_num)
    have h_le_6345 : (G^[6] g + 2) ^ 2 ≤ G^[7] g := iterate_majorant_sq_le hG g 6
    have hN : G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ G' g := by
      calc G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ (G^[6] g + 2) * (G^[6] g + 2) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ ≤ G' g := by nlinarith
    refine arithmetic_tuple_bound_mono hR ?_ ?_
    · have : G^[4] g ≤ G^[9] g := iterate_mono_of_prime_power_window hG g (by norm_num)
      omega
    · calc (G (G (2 * G (G g))) : ℝ) * (1 + ∑ k, ht (c'' k))
          ≤ G (G (2 * G (G g))) * (((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * height_1 c₀) :=
            mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
        _ = ((G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) : ℕ) : ℝ) * height_1 c₀ := by push_cast; ring
        _ ≤ G' g * height_1 c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by linarith)
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap F K').injective
  have h_loc_10538 : height_polynomial_bound (G g) B₁ := height_polynomial_bound_rename _ h_loc_7283
  have h_loc_17825 : ∀ l, height_polynomial_bound (G g) (A₁ l) := fun l => height_polynomial_bound_rename _ (h_loc_23078 l)
  by_cases h_mem_1702 : eval_polynomial_mv_polynomial c'' t ϑ B₁ = 0
  · exact Or.inl (hrel B₁ (height_polynomial_bound_mono h_loc_10538 (by omega)) h_ne_zero_437 h_mem_1702)
  by_cases h_loc_23649 : eval_polynomial_mv_polynomial c'' t ϑ (Polynomial.derivative W₁) = 0
  · exact Or.inl (hrel _ (height_polynomial_bound_derivative h_arg_3733) (eval_of_nested_relation _ _ _ h_arg_3480 h_arg_14750 h_loc_17703) h_loc_23649)
  right
  have h_loc_18213 : MonicPolynomialSystem.exists_geometric_bound_of_generators ⟨W₁, B₁, A₁, h_arg_3480⟩ c'' t ϑ = x :=
    funext fun l => by rw [MonicPolynomialSystem.exists_geometric_bound_of_generators, ← h_loc_11024 l, mul_div_cancel_left₀ _ h_mem_1702]
  have h_loc_21028 : ∀ i, Bounded_1 g (ρ i) := fun i => bounded_of_rename_injective Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : MonicPolynomialSystem.Regular_1 ⟨W₁, B₁, A₁, h_arg_3480⟩ c'' t ϑ := ⟨h_loc_70, h_loc_23649, fun l => by rw [h_loc_18213]; exact h_loc_14065.ne_zero l⟩
  have h_loc_25062 : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := house_zero_2 (.inr i) (by simp [hT, exists_embedding_transcendental_image])
    simpa [presentation_relation, hρ i, aeval_rename] using this
  have h1 : G g ≤ G^[3] g := iterate_mono_of_prime_power_window hG g (i := 1) (j := 3) (by norm_num)
  have h_loc_10789 : MonicPolynomialSystem.Pol_100 ⟨W₁, B₁, A₁, h_arg_3480⟩ ρ (G^[3] g) :=
    ⟨h_le_10, height_polynomial_bound_mono h_arg_3733 (by omega), height_polynomial_bound_mono h_loc_10538 h1, fun l => height_polynomial_bound_mono (h_loc_17825 l) h1,
      fun i => bombieri_lang_height_conjecture_1.effective_form_bound_mono (by omega) (h_loc_21028 i)⟩
  have h3 : G^[3] g ≤ G' g := (iterate_mono_of_prime_power_window hG g (by norm_num)).trans h_loc_102
  have h5 : G^[5] g ≤ G' g := (iterate_mono_of_prime_power_window hG g (by norm_num)).trans h_loc_102
  refine ⟨γ' ⊕ δ, inferInstance, ⟨W₁, B₁, A₁, h_arg_3480⟩, c'', ϑ, polynomial_size_bounds_mono_2 h_loc_10789 h3, fun k => (h_mem_1800 k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (by linarith)),
    hV F (γ' ⊕ δ) σ K' 𝓛.s r ⟨W₁, B₁, A₁, h_arg_3480⟩ ρ c'' 𝓛.e x' h_loc_19482 h_loc_15290 h_loc_17703 h_arg_14750 h_ne_zero_437 h_loc_3729 h_loc_25062, hreg, h_loc_18213,
    ⟨θ₁, 1, bombieri_lang_height_conjecture_1.effective_form_bound_mono (h1.trans h3) (bombieri_lang_height_conjecture_1.bounded_rename_of_le hθ _),
      ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by simp [ϑ, eval_nested_mv_polynomial, aeval_def]⟩, ?_, ?_⟩
  ·
    refine hS F σ r 𝓛 c₀ x V A (γ' ⊕ δ) ⟨W₁, B₁, A₁, h_arg_3480⟩ c'' (Sum.inl ∘ j) ϑ h_arg_13658.1 h_loc_14065 hreg h_loc_18213 ?_
    intro S _ _ t' θ' h_loc_7050 h_ne_zero_1238
    let A₂ : (γ' ⊕ δ) ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B₁ * Polynomial.C (X (.inl k))) A₁
    have h_loc_23224 : (fun l => eval_polynomial_mv_polynomial (algebraMap F K' ∘ c'') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 (A₂ l) /
        eval_polynomial_mv_polynomial (algebraMap F K' ∘ c'') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 B₁) = Sum.elim (algebraMap F K' ∘ c'') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, eval_polynomial_mv_polynomial, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h_ne_zero_437 ⊢
        rw [mul_div_cancel_left₀ _ h_ne_zero_437]; simp [eval_nested_mv_polynomial]
      · simp only [A₂, Sum.elim_inr]; rw [← h_loc_3729 l, mul_div_cancel_left₀ _ h_ne_zero_437]
    have h_loc_1462 : (fun l => eval_polynomial_mv_polynomial (algebraMap F S ∘ c'') t' θ' (A₂ l) *
        Ring.inverse (eval_polynomial_mv_polynomial (algebraMap F S ∘ c'') t' θ' B₁)) = Sum.elim (algebraMap F S ∘ c'')
          (fun l => eval_polynomial_mv_polynomial (algebraMap F S ∘ c'') t' θ' (A₁ l) *
            Ring.inverse (eval_polynomial_mv_polynomial (algebraMap F S ∘ c'') t' θ' B₁)) := by
      funext l
      rcases l with k | l
      · have wed_100 := Ring.mul_inverse_cancel _ h_ne_zero_1238
        simp only [A₂, Sum.elim_inl, eval_polynomial_mv_polynomial, Polynomial.eval₂_mul, Polynomial.eval₂_C] at wed_100 ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B₁), mul_assoc, wed_100, mul_one]; simp [eval_nested_mv_polynomial]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (exists_embedding_transcendental_image 𝓛)
      · exact Or.inr hi
      left
      have h_mem_2404 : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have eq_zero_of_rat_mul_integral : aeval (Sum.elim (algebraMap F K' ∘ c'') x') (rename (Sum.map (Sum.inl ∘ j) id) (presentation_relation 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap F K' ∘ c'') x' ∘ Sum.map (Sum.inl ∘ j) id =
            Sum.elim (algebraMap F K' ∘ c₀) x' := by
          funext l; rcases l with k | l
          · simp [c'', ← h_arg_13658.1]
          · rfl
        rw [heq]; exact house_zero_2 i h_mem_2404
      have hgen : eval_polynomial_mv_polynomial (algebraMap F K' ∘ c'') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482
          (cyc_100 B₁ A₂ (rename (Sum.map (Sum.inl ∘ j) id) (presentation_relation 𝓛 i))) = 0 := by
        rw [cyclotomic_eval_eq_aeval _ _ _ _ _ _ h_ne_zero_437, h_loc_23224, eq_zero_of_rat_mul_integral, mul_zero]
      have h := h_mem_389 F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 W₁ _ h_loc_15290 h_arg_3480 h_loc_17703 h_arg_14750 hgen t' θ' h_loc_7050
      rw [eval_nested_of_is_unit _ _ _ _ _ _ h_ne_zero_1238, h_loc_1462] at h
      exact (h_ne_zero_1238.pow _).mul_right_eq_zero.1 h
    · have hgen : eval_polynomial_mv_polynomial (algebraMap F K' ∘ c'') (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482
          (A₁ (exists_embedding_transcendental_image 𝓛 i) - B₁ * Polynomial.C (X (.inr i))) = 0 := by
        have := h_loc_3729 (exists_embedding_transcendental_image 𝓛 i)
        simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [eval_nested_mv_polynomial]
      have h := h_mem_389 F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 W₁ _ h_loc_15290 h_arg_3480 h_loc_17703 h_arg_14750 hgen t' θ' h_loc_7050
      simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have wed_100 := Ring.mul_inverse_cancel _ h_ne_zero_1238
      simp only [eval_polynomial_mv_polynomial] at wed_100 ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, wed_100, one_mul]
      simp [eval_nested_mv_polynomial]
  ·
    intro E _ _ z t₀ h_loc_18741 h hz h_arg_1361 h_loc_16935
    have h_loc_6497 : 1 ≤ (G^[5] g : ℝ) * height_1 c₀ := by
      have : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast h_le_5345.trans (iterate_mono_of_prime_power_window hG g (i := 1) (j := 5) (by norm_num))
      nlinarith
    rcases h_arg_10792 h_mem_389 a G hG (h_arg_3054 h_mem_389 a G hG hInv h_loc_11784) F (γ' ⊕ δ) σ 𝓛.s r (G^[3] g) ⟨W₁, B₁, A₁, h_arg_3480⟩ ρ c'' t ϑ
        (G^[5] g * height_1 c₀) K' (x' ∘ exists_embedding_transcendental_image 𝓛) h_loc_19482 ha h_loc_10789 h_loc_6497 h_mem_1800 hreg h_loc_15290 h_arg_14750 over_object E z t₀ h_loc_18741 h hz h_arg_1361
        h_loc_16935 with hR | hR
    · left
      have h7 : G^[4] (G^[3] g) = G^[7] g := (Function.iterate_add_apply G 4 3 g).symm
      have h_le_4445 : G^[7] g * G^[5] g ≤ G^[8] g := iterate_mul_iterate_le_succ hG g (by norm_num) (by norm_num)
      have h_loc_69 : G^[8] g ≤ G^[9] g := iterate_mono_of_prime_power_window hG g (by norm_num)
      refine arithmetic_tuple_bound_mono hR (by rw [h7]; omega) ?_
      rw [h7]
      have h_loc_20248 : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast h_le_5345.trans (iterate_mono_of_prime_power_window hG g (i := 1) (j := 5) (by norm_num))
      have h_loc_24203 : ((G^[7] g : ℕ) : ℝ) * G^[5] g ≤ G' g := by exact_mod_cast h_le_4445.trans (h_loc_69.trans h_loc_102)
      exact mul_add_le_of_product_bound (Nat.cast_nonneg _) h_loc_20248 h_loc_24203 h_le_2133 (abs_nonneg h)
    · exact Or.inr hR

end w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
