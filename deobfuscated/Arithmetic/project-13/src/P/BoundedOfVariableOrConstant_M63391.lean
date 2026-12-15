import P.PlaceSelectionHeightInequality_M18404
import P.DegreeCoeffBoundVariable_M04010
import P.MemWeightFiltrationMono_M33370
import P.MemBinaryPadicWeightFiltrationOfLe_M92991
import P.HeightPowLeMul_M15014

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1.RingOfIntegers_5
open MvPolynomial NumberField Module w_arith.V
open w_arith.V.is_adapted_family (specialize)
open w_arith.V.EffectiveForm_1 (Bounded_1)
open w_arith.V.EffectiveForm_1.FiniteIndexData.AuxiliaryPolynomialBounds_1 (degree_coeff_bound_variable bounded_sub_succ_1 bounded_prod_var_pow)
open w_arith.V.EffectiveForm_1.Pol_100.mv_polynomial_relation_condition_2 (bounded_add_2 mv_polynomial_mul_bounded_add effective_form_bound_mono)
open w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.bombieri_lang_height_bounds_1 (bounded_rename_of_le)
open w_arith.V.is_adapted_family.ArithmeticSpecialization_2 (specialize_rename specialize_rename_inr)

variable {γ α β σ μ : Type}

def auxiliary_relation_polynomials (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl _) => X (.inr (.inr (.inl 1))) -
      (1 + X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e)
          (monomial (mon i) 1) +
        X (.inr (.inr (.inl 2))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem specialize_relation_polynomial {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R)
    (q : β ⊕ Unit ⊕ μ × μ) :
    specialize c (auxiliary_relation_polynomials den num e E mon q) =
      auxiliary_relation_polynomial (specialize c den) (fun l => specialize c (num l)) e E mon q := by
  have hX : ∀ v : parameter_index_type α β μ, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have log_height_add_le_of_finrank_le : ∀ P Q : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have ten_101 : ∀ (P : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ) (m : ℕ), specialize c (P ^ m) =
      specialize c P ^ m :=
    fun P m => map_pow _ P m
  have bounded_field_representation_one : specialize c (1 : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ) = 1 := map_one _
  rcases q with l | _ | ⟨b, i⟩
  · simp only [auxiliary_relation_polynomials, auxiliary_relation_polynomial, hsub, hmul, hX, specialize_rename]
  · simp only [auxiliary_relation_polynomials, auxiliary_relation_polynomial, hsub, log_height_add_le_of_finrank_le, hmul, ten_101, bounded_field_representation_one, hX, specialize_rename]
  · simp only [auxiliary_relation_polynomials, auxiliary_relation_polynomial, hsub, log_height_add_le_of_finrank_le, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ parameter_index_type α β μ) =
        Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      specialize_rename_inr]
    simp

theorem bounded_of_variable_or_constant {τ : Type} : Bounded_1 0 (1 : MvPolynomial τ ℤ) := by
  have h := bounded_prod_var_pow (τ := τ) 0
  simpa using h

theorem bounded_pow_1 {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (hP : Bounded_1 g P) (m : ℕ) :
    Bounded_1 (g * m) (P ^ m) := by
  induction m with
  | zero => simpa using (bounded_of_variable_or_constant (τ := τ))
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact mv_polynomial_mul_bounded_add ih hP

theorem bounded_rational_substitution_1 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) {g : ℕ} (hg : 1 ≤ g) (hden : Bounded_1 g den)
    (hnum : ∀ l, Bounded_1 g (num l))
    (hE : E ≤ g) (h_monic_17 : ∀ i, (mon i).degree ≤ g) (q : β ⊕ Unit ⊕ μ × μ) :
    Bounded_1 (g * g + g + 4) (auxiliary_relation_polynomials den num e E mon q) := by
  have h_le_943 : g * E ≤ g * g := Nat.mul_le_mul_left g hE
  rcases q with l | _ | ⟨b, i⟩
  · simp only [auxiliary_relation_polynomials]
    exact effective_form_bound_mono (by omega) (bounded_sub_succ_1 (mv_polynomial_mul_bounded_add (bounded_rename_of_le _ hden) (degree_coeff_bound_variable _))
      (effective_form_bound_mono (by omega) (bounded_rename_of_le _ (hnum l))))
  · simp only [auxiliary_relation_polynomials]
    have h1 := mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (Sum.inr (Sum.inr (Sum.inl 0)) : γ ⊕ parameter_index_type α β μ))
      (bounded_pow_1 (bounded_rename_of_le (Sum.map id (Sum.inl ∘ Sum.inl)) hden) E)
    have h2 := bounded_add_2 (effective_form_bound_mono (Nat.zero_le (1 + g * E)) bounded_of_variable_or_constant) h1
    exact effective_form_bound_mono (by omega) (bounded_sub_succ_1
        (effective_form_bound_mono (by omega : 1 ≤ 1 + g * E + 1) (degree_coeff_bound_variable _)) h2)
  · simp only [auxiliary_relation_polynomials]
    have h1 := mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) :
        γ ⊕ parameter_index_type α β μ))
      (bounded_rename_of_le (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (bounded_prod_var_pow (mon i)))
    have h2 := mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (Sum.inr (Sum.inr (Sum.inl 2)) : γ ⊕ parameter_index_type α β μ))
      (degree_coeff_bound_variable (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ parameter_index_type α β μ))
    have h3 := bounded_add_2 (effective_form_bound_mono (by have := h_monic_17 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (effective_form_bound_mono (by omega : 1 + 1 ≤ g + 1) h2)
    exact effective_form_bound_mono (by nlinarith) (bounded_sub_succ_1
        (effective_form_bound_mono (by omega : 1 ≤ g + 1 + 1) (degree_coeff_bound_variable _)) h3)

theorem adapted_family_specialize_comp {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (P : MvPolynomial (γ ⊕ α) ℤ) : map f (specialize c P) = specialize (f ∘ c) P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => cases i <;> simp [hP]

theorem log_residue_norm_nat_cast {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    log_residue_norm (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F)
        (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold log_residue_norm w_arith.derivation_finset_prod
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp

theorem witt_coeff_zero_ne_of_unit {p : ℕ} [Fact p.Prime] {x : witt_vector_ring p} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1.RingOfIntegers_5

end

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1.ArithmeticSpecialization
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open w_arith.V.is_adapted_family (specialize weighted_witt_fraction_bound TwistedHolomorphicRepresentation number_field_polynomial_bound_holds_6)
open w_arith.V.EffectiveForm_1 (Bounded_1 Num_100)
open w_arith.V.EffectiveForm_1.FiniteIndexData (number_field_polynomial_condition_26)
open w_arith.V.EffectiveForm_1.FiniteIndexData.AuxiliaryPolynomialBounds_1 (multiindex_of_degree)
open w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples (polynomial_local_condition_holds polynomial_property_holds witt_denominator_nonzero)
open w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples.ArithmeticPolynomials_11 (commutator_height_one lie_hom_nat_cast height_pow_le_mul monomial_bound_of_degree
  integral_matrix_estimate_1)
open Fintype (card)
open w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition.local_coordinates_polynomial_valuation_bound (log_residue_norm_mul log_residue_norm_le)
open w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1.RingOfIntegers_5 (auxiliary_relation_polynomials specialize_relation_polynomial bounded_rational_substitution_1
  adapted_family_specialize_comp log_residue_norm_nat_cast witt_coeff_zero_ne_of_unit)

def nat_function_growth_condition_4 (G : ℕ → ℕ) (N n k a a' κ E c₀ : ℕ) : Prop :=
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (witt_vector_ring p)) (num : β → MvPolynomial α (witt_vector_ring p)) (e : σ → α) (u : α)
    (mon : μ → σ →₀ ℕ)
    (τ : parameter_index_type α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N →
        Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
        weighted_witt_fraction_bound p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : parameter_index_type α β μ → witt_vector_ring p,
      witt_polynomial_weight_condition p n 3 k' x (auxiliary_relation_polynomial den num e E mon) (distinguished_sum_index u) (capped_power a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den *
          (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def uniform_coordinate_bound (G : ℕ → ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F))
      (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), number_field_bound (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, lie_hom_of_commutator ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (log_residue_norm (z (u j)) / J)) → M ≠ 0 →
        log_residue_norm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_ring p), IsUnit (σ M) ∧ k < p ∧
      witt_polynomial_weight_condition p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

theorem scale_parameter_inequality {c a' Γ s L J r₀ ε W g ι : ℝ} (blo_104 : 0 < J) (hs : s = (L - r₀ * J + ε) / J)
    (hε : ε ≤ r₀ * J / 2) (h_ne_zero_245 : s ≤ W) (ha' : 0 ≤ a') (h_le_6979 : 0 ≤ Γ)
    (hΓ : Γ = 2 * g * (c + a' * (W + 1) + 1))
    (hr₀ : r₀ * g = 1) (hι : ι ≤ 1) : c + (a' + Γ) * s + ι ≤ Γ * (L / J) := by
  have e1 : L / J = s + (r₀ * J - ε) / J := by rw [hs]; field_simp; ring
  have e2 : r₀ / 2 ≤ (r₀ * J - ε) / J := by rw [le_div_iff₀ blo_104]; linarith
  have spe_100 : Γ * (r₀ / 2) = c + a' * (W + 1) + 1 := by
    rw [hΓ]; linear_combination (c + a' * (W + 1) + 1) * hr₀
  have finite_prime_condition_of_max_valuation_diff : a' * s ≤ a' * (W + 1) := mul_le_mul_of_nonneg_left (by linarith) ha'
  have integral_polynomial_hypothesis_of_aux_conditions := mul_le_mul_of_nonneg_left e2 h_le_6979
  have eval_zero_combination_eq_sq : (a' + Γ) * s = a' * s + Γ * s := by ring
  rw [e1, mul_add]
  linarith

set_option maxHeartbeats 1600000 in
theorem rational_coordinates_of_bihomogeneous (exists_bihomogeneous_coordinates : number_field_extension_condition_5) (cancel : model_lifting_polynomial_condition) {G : ℕ → ℕ} (hG : Num_100 G)
    (bound : number_field_polynomial_condition_26 G) (short : coefficient_condition G)
    {γ α β σ : Type} [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g c₀ W Γ k' B : ℕ)
    (r₀ ρ ρ' : ℝ)
    [DecidableEq (multiindex_of_degree σ κ)] (hn : 0 < n) (hg : 1 ≤ g) (hden : Bounded_1 g den)
    (hnum : ∀ l, Bounded_1 g (num l)) (hE : E ≤ g) (hκ : κ ≤ g) (hc₀ : nat_function_growth_condition_4 G g n k a a' κ E c₀)
    (hW : W = κ * k + G (card (multiindex_of_degree σ κ)) + 2)
    (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hk' : G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G (card (multiindex_of_degree σ κ)) + k + G g * (k + 1) +
      card (multiindex_of_degree σ κ) * (W + G (card (multiindex_of_degree σ κ))) +
          (card (multiindex_of_degree σ κ)).factorial +
      (g * g + g + 4)) ≤ k')
    (h_loc_17569 : uniform_coordinate_bound G (parameter_index_type α β (multiindex_of_degree σ κ))
        (β ⊕ Unit ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ)
      n 3 k' ρ')
    (hB1 : 1 ≤ B) (contains_special_linear_2 : G (card (parameter_index_type α β (multiindex_of_degree σ κ)) +
      card (β ⊕ Unit ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ) + n + 3 + k') ≤ B)
    (hρ : 0 < ρ) (h_le_5827 : ρ ≤ 1) (h_le_2802 : ρ * (2 * g * (G (card (multiindex_of_degree σ κ)) + 1)) ≤ 1)
    (h_le_1549 : ρ * G (g * g + g + 4) ≤ ρ') (h_le_462 : ρ ≤ ρ') (hr₀ : r₀ * g = 1) :
    ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      IntegralCoordinateHeightBounds den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * log_residue_norm (z (.inl u)) →
      (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_ring p), k < p → IsUnit (s M) →
        sum_coordinate_data p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
        weighted_witt_fraction_bound p _ n (specialize (s ∘ c) den)
            (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
      TwistedHolomorphicRepresentation κ (r₀ * J) fun i => z (.inl (e i)) := by
  intro F _ _ J γ' c z τ M hP hγ' h_loc_15676 h_loc_5765
  by_contra hno
  set μ := multiindex_of_degree σ κ with hμ
  set cs := G (card μ) with hcs
  set m := card μ with hm
  have hl := number_field_polynomial_bound_holds_6 F
  obtain ⟨hfE, special_linear⟩ := exists_bihomogeneous_coordinates F
  have h_le_4689 : 1 ≤ logarithmic_field_height F := hfE ▸ (special_linear 1).1
  have h_le_4063 : logarithmic_field_height F ≤ ρ * J := by rw [← hfE]; exact ((special_linear 1).2.2 B hB1).trans hP.local_log_height
  have h_loc_16021 : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have h_le_3078 : ρ * J ≤ J := mul_le_of_le_one_left h_loc_16021.le h_le_5827
  have h_le_2506 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have h_le_7271 : logarithmic_field_height F ≤ J := by linarith
  have h_loc_2069 : r₀ = 1 / g := (eq_div_iff (by positivity)).2 hr₀
  have h_lt_823 : 0 < r₀ := by rw [h_loc_2069]; positivity
  have h_le_1400 : r₀ ≤ 1 := by rw [h_loc_2069, div_le_one (by positivity)]; exact_mod_cast hg
  have h_loc_1131 : ∀ x : 𝓞 F, 0 ≤ lie_hom_of_commutator x := fun x => (hl.2 x 0).2.2.2.1
  have hz : ∀ l, lie_hom_of_commutator (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 h_loc_16021.le)
  have h_le_4907 : ∀ l, 0 ≤ τ l := fun l => (mul_nonneg_iff_of_pos_right h_loc_16021).1
      ((h_loc_1131 _).trans (hP.size l).1)
  have h_loc_1919 := hG.add_two_le_majorant_1 (g + n + k + a + a' + κ + E + Γ)
  have hkk' : k ≤ k' := by omega
  have h_le_5654 : a ≤ k' := by omega
  have h_le_820 : Γ ≤ k' := by omega
  have h_le_8302 : g * g + g + 4 ≤ k' := by omega
  have hK1 : ((c₀ * k + 4 + E * (G g * (k + 1)) : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  have hK2 : ((2 * W + cs : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show _ ≤ k' by omega)
  have polynomial_extension : ((k + G g * (k + 1) + m * (W + cs) + m.factorial : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  push_cast at hK1 hK2 polynomial_extension
  have h_loc_4498 : (1 : ℝ) ≤ k' := by exact_mod_cast (show 1 ≤ k' by omega)
  have hinv : 1 / (k' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h_loc_4498
  have analytic_compatibility_1 : (W : ℝ) = κ * k + cs + 2 := by rw [hW]; push_cast; ring
  have h_loc_13239 : (Γ : ℝ) = 2 * g * (c₀ * k + a' * (W + 1) + 1) := by rw [hΓ]; push_cast; ring
  set y : μ → 𝓞 F := fun i => (i.1).prod fun j m => z (.inl (e j)) ^ m with h_arg_2900
  have hy : ∀ i, lie_hom_of_commutator (y i) ≤ κ * k * J := fun i => by
    have h := monomial_bound_of_degree number_field_polynomial_bound_holds_6 i.1 (fun j => z (.inl (e j))) (B := k * J) fun j => hz _
    rw [i.2, ← mul_assoc] at h
    exact h
  have hrel : ∀ cc : μ → 𝓞 F, (∀ i, lie_hom_of_commutator (cc i) ≤ r₀ * J) → ∑ i, cc i * y i = 0 → cc = 0 := by
    intro cc hcc hsum
    by_contra eva_108
    exact hno (polynomial_local_condition_holds σ μ κ Subtype.val Subtype.val_injective (fun b => b.2) F
        (fun j => z (.inl (e j)))
      (r₀ * J) cc (by positivity) hcc eva_108 hsum)
  obtain ⟨C, h_le_5179, hC⟩ := short μ
  have h_loc_15935 : (0 : ℝ) ≤ cs := Nat.cast_nonneg _
  have h_le_1304 : 0 ≤ logarithmic_field_height F := by linarith
  have h_le_6028 : C * logarithmic_field_height F ≤ cs * logarithmic_field_height F := mul_le_mul_of_nonneg_right h_le_5179 h_le_1304
  have h_loc_10674 : (cs : ℝ) * ρ ≤ r₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left h_le_2802 h_lt_823.le
    have h2 : r₀ * (ρ * (2 * g * ((cs : ℝ) + 1))) = 2 * ((cs : ℝ) * ρ) + 2 * ρ := by
      linear_combination (2 * ρ * (cs + 1)) * hr₀
    linarith only [h1, h2, hρ]
  have h_loc_15688 : (cs : ℝ) * logarithmic_field_height F ≤ r₀ * J / 2 := by
    have h1 := mul_le_mul_of_nonneg_left h_le_4063 h_loc_15935
    have h2 := mul_le_mul_of_nonneg_right h_loc_10674 h_loc_16021.le
    have h3 : (cs : ℝ) * (ρ * J) = cs * ρ * J := by ring
    have h4 : r₀ / 2 * J = r₀ * J / 2 := by ring
    linarith only [h1, h2, h3, h4]
  have h_le_3577 : 0 ≤ r₀ * J := by positivity
  set h_loc_21284 : ℝ := r₀ * J + κ * k * J + cs * logarithmic_field_height F with h_loc_6197
  have h_le_5547 : 0 ≤ h_loc_21284 := by
    have : (0 : ℝ) ≤ κ * k * J := by positivity
    have : 0 ≤ (cs : ℝ) * logarithmic_field_height F := mul_nonneg h_loc_15935 h_le_1304
    linarith
  set w : ℕ := ⌈Real.exp h_loc_21284⌉₊ with h_arg_5646
  have h_le_5400 : 1 ≤ Real.exp h_loc_21284 := Real.one_le_exp h_le_5547
  have h_le_3704 : Real.exp h_loc_21284 ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast h_le_5400.trans h_le_3704
  have h_loc_10126 : (0 : ℝ) < w := by exact_mod_cast hw1
  have h_le_692 : h_loc_21284 ≤ Real.log w := (Real.log_exp h_loc_21284).symm.le.trans
      (Real.log_le_log (Real.exp_pos _) h_le_3704)
  have h_le_6711 : Real.log w ≤ h_loc_21284 + 1 := by
    have h_loc_20890 : (w : ℝ) < Real.exp h_loc_21284 + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (h_loc_21284 + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos h_loc_21284).le
      linarith
    exact (Real.log_le_log h_loc_10126 h2).trans (Real.log_exp _).le
  have h_loc_20357 : (cs : ℝ) * logarithmic_field_height F ≤ cs * J := mul_le_mul_of_nonneg_left h_le_7271 h_loc_15935
  have h_le_3331 : r₀ * J ≤ J := mul_le_of_le_one_left h_loc_16021.le h_le_1400
  have h_le_1078 : Real.log w ≤ W * J := by
    have h : (W : ℝ) * J = κ * k * J + cs * J + 2 * J := by rw [analytic_compatibility_1]; ring
    linarith only [h_le_6711, h_loc_6197, h_le_3331, h_loc_20357, hJ1, h]
  have h_loc_6227 : lie_hom_of_commutator (w : 𝓞 F) = Real.log w := by
    have h := lie_hom_nat_cast (F := F) number_field_polynomial_bound_holds_6 w
    rw [h]
    unfold w_arith.derivation_finset_prod
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, dif_105, hb⟩ := hC F y w (r₀ * J) (κ * k * J) h_le_3577 hy (by linarith) hrel
  set mm : μ → μ → 𝓞 F := fun b i => t b * y i + (w : 𝓞 F) * v b i with h_arg_3988
  have hmm : ∀ b i, lie_hom_of_commutator (mm b i) ≤ Real.log w - r₀ * J + cs * logarithmic_field_height F := fun b i => by
    linarith [(hb b i).1]
  have h_le_7191 : ∀ b i, lie_hom_of_commutator (mm b i) ≤ (W + cs) * J := fun b i => by
    have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
    linarith only [hmm b i, h_le_1078, h_loc_20357, h_le_3577, h]
  have h_le_4259 : ∀ b, lie_hom_of_commutator (t b) ≤ 2 * W * J := fun b => by linarith [(hb b b).2.1]
  have h_le_18 : ∀ b i, lie_hom_of_commutator (v b i) ≤ 2 * W * J := fun b i => by linarith [(hb b i).2.2]
  set D := eval_nested_mv_polynomial c (z ∘ Sum.inl) den with h_arg_1973
  have h_loc_18233 : (0 : ℝ) ≤ k * J := by positivity
  have h_le_4501 : J ≤ (k + 1) * J := by linarith only [h_loc_18233, show ((k : ℝ) + 1) * J = k * J + J by ring]
  have h_loc_12468 : (1 : ℝ) ≤ (k + 1) * J := hJ1.trans h_le_4501
  have h_le_3096 : lie_hom_of_commutator D ≤ G g * ((k + 1) * J) :=
    ((bound γ α den g hden).2 F c ((k + 1) * J) h_loc_12468
        (fun j => (hP.small j).trans (h_le_3078.trans h_le_4501))).2
      (z ∘ Sum.inl) fun l => (hz (.inl l)).trans
          (by linarith only [h_loc_16021, show ((k : ℝ) + 1) * J = k * J + J by ring])
  have h_loc_13303 : (0 : ℝ) ≤ c₀ * k * J := by positivity
  have hXe : ((c₀ : ℝ) * k + 2) * J = c₀ * k * J + 2 * J := by ring
  have h_loc_1940 : 2 * logarithmic_field_height F ≤ (c₀ * k + 2) * J := by linarith only [h_le_7271, h_loc_13303, hXe]
  obtain ⟨a0, ha0, hU⟩ := cancel F (D ^ E) ((c₀ * k + 2) * J) (pow_ne_zero E hP.det_den_ne_zero) h_loc_1940
  set U := 1 + a0 * D ^ E with h_arg_1752
  have hUle : lie_hom_of_commutator U ≤ (c₀ * k + 4 + E * (G g * (k + 1))) * J := by
    have h1 := (hl.2 1 (a0 * D ^ E)).2.1
    rw [commutator_height_one number_field_polynomial_bound_holds_6, max_eq_right (h_loc_1131 _)] at h1
    have h2 := (hl.2 a0 (D ^ E)).1
    have h3 := (height_pow_le_mul number_field_polynomial_bound_holds_6 D E).trans (mul_le_mul_of_nonneg_left h_le_3096 (Nat.cast_nonneg E))
    have h4 : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
        c₀ * k * J + 2 * J + E * (G g * ((k + 1) * J)) + 2 * J := by ring
    linarith only [h1, h2, h3, h4, ha0, hJ1, hXe]
  have h_le_4829 : (c₀ * k + 1) * J ≤ log_residue_norm U := by
    have h : ((c₀ : ℝ) * k + 1) * J = c₀ * k * J + J := by ring
    linarith only [hU, hXe, h, hJ1]
  set x : parameter_index_type α β μ → 𝓞 F := Sum.elim z (Sum.elim ![a0, U, (w : 𝓞 F)]
    (Sum.elim t fun q => if q.2.2 then mm q.1 q.2.1 else v q.1 q.2.1)) with h_arg_1444
  have h_loc_14002 : (W : ℝ) * J ≤ 2 * W * J := by
    have : (0 : ℝ) ≤ W * J := by positivity
    linarith
  have h_loc_765 := mul_le_mul_of_nonneg_right hK2 h_loc_16021.le
  have h_le_8727 : ∀ l, lie_hom_of_commutator (x (.inr l)) ≤ k' * J := by
    have h_loc_14995 := mul_le_mul_of_nonneg_right hK1 h_loc_16021.le
    have h_loc_12647 : (2 * (W : ℝ) + cs) * J = 2 * W * J + cs * J := by ring
    have h_loc_5290 : (0 : ℝ) ≤ cs * J := by positivity
    rintro (i | b | ⟨b, i, _ | _⟩)
    · fin_cases i
      · show lie_hom_of_commutator a0 ≤ k' * J
        have h : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
            c₀ * k * J + 2 * J + (2 * J + E * (G g * (k + 1)) * J) := by ring
        have : (0 : ℝ) ≤ E * (G g * (k + 1)) * J := by positivity
        linarith only [ha0, hXe, h, h_loc_14995, hJ1, this]
      · exact hUle.trans h_loc_14995
      · show lie_hom_of_commutator (w : 𝓞 F) ≤ k' * J
        rw [h_loc_6227]
        linarith only [h_le_1078, h_loc_14002, h_loc_765, h_loc_12647, h_loc_5290]
    · show lie_hom_of_commutator (t b) ≤ k' * J
      linarith only [h_le_4259 b, h_loc_765, h_loc_12647, h_loc_5290]
    · show lie_hom_of_commutator (v b i) ≤ k' * J
      linarith only [h_le_18 b i, h_loc_765, h_loc_12647, h_loc_5290]
    · show lie_hom_of_commutator (mm b i) ≤ k' * J
      have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
      linarith only [h_le_7191 b i, h_loc_765, h_loc_12647, h, h_loc_14002]
  set h_loc_20110 : parameter_index_type α β μ → ℝ := Sum.elim τ fun l => lie_hom_of_commutator (x (.inr l)) / J with h_arg_14185
  have h_le_4076 : ∀ l, lie_hom_of_commutator (x l) ≤ h_loc_20110 l * J ∧ h_loc_20110 l ≤ k' := by
    rintro (l | l)
    · exact ⟨(hP.size l).1, (hP.size l).2.trans (by exact_mod_cast hkk')⟩
    · exact ⟨(div_mul_cancel₀ _ h_loc_16021.ne').symm.le, (div_le_iff₀ h_loc_16021).2 (h_le_8727 l)⟩
  set rels : β ⊕ Unit ⊕ μ × μ → MvPolynomial (parameter_index_type α β μ) (𝓞 F) :=
    fun q => specialize c (auxiliary_relation_polynomials den num e E (Subtype.val : μ → σ →₀ ℕ) q) with h_arg_5443
  have exi_115 : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = eval_nested_mv_polynomial c (z ∘ Sum.inl) f := fun f =>
    polynomial_property_holds γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have h_le_8413 : ∀ q, (rels q).totalDegree ≤ k' ∧ (∀ a, lie_hom_of_commutator ((rels q).coeff a) ≤ ρ' * J) ∧
      eval x (rels q) = 0 := by
    intro q
    have hbq := bound γ (parameter_index_type α β μ) (auxiliary_relation_polynomials den num e E Subtype.val q) (g * g + g + 4)
      (bounded_rational_substitution_1 den num e E Subtype.val hg hden hnum hE (fun i => i.2.trans_le hκ) q)
    refine ⟨(hbq.1 _ c).trans h_le_8302, fun a => ((hbq.2 F c (ρ * J) h_le_2506 hP.small).1 a).trans ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right h_le_1549 h_loc_16021.le
      have h2 : ((G (g * g + g + 4) : ℕ) : ℝ) * (ρ * J) = ρ * G (g * g + g + 4) * J := by ring
      linarith only [h1, h2]
    · show eval x (specialize c (auxiliary_relation_polynomials den num e E Subtype.val q)) = 0
      rw [specialize_relation_polynomial]
      rcases q with l | _ | ⟨b, i⟩
      · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
          rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
        rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
        show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl)
            (specialize c (num l)) = 0
        rw [exi_115, exi_115, hP.rel l, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 1)) - (1 + X (Sum.inr (Sum.inl 0)) *
          rename (Sum.inl ∘ Sum.inl) (specialize c den) ^ E)) = 0
        rw [map_sub, map_add, map_one, map_mul, map_pow, eval_X, eval_X, eval_rename]
        show U - (1 + a0 * eval (z ∘ Sum.inl) (specialize c den) ^ E) = 0
        rw [exi_115]
        exact sub_self _
      · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X
            (Sum.inr (Sum.inr (Sum.inl b))) *
          rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (Subtype.val i) 1) + X (Sum.inr (Sum.inl 2)) *
            X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
        rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename,
            eval_monomial, one_mul]
        exact sub_self (mm b i)
  set cont_diff_at_smul_fderiv_apply : ℝ := (Real.log w - r₀ * J + cs * logarithmic_field_height F) / J with h_arg_10803
  have h_le_2947 : 0 ≤ cont_diff_at_smul_fderiv_apply := by
    have h1 : (0 : ℝ) ≤ κ * k * J := by positivity
    have h2 : 0 ≤ (cs : ℝ) * logarithmic_field_height F := mul_nonneg h_loc_15935 h_le_1304
    exact div_nonneg (by linarith only [h_le_692, h_loc_6197, h1, h2]) h_loc_16021.le
  have h_le_761 : cont_diff_at_smul_fderiv_apply ≤ W := by
    rw [h_arg_10803, div_le_iff₀ h_loc_16021]
    linarith only [h_le_1078, h_loc_15688, h_le_3577]
  set h_loc_3605 : ℕ → ℝ := fun j => match j with
    | 0 => c₀ * k
    | 1 => γ'
    | _ => c₀ * k + (a' + Γ) * cont_diff_at_smul_fderiv_apply with h_arg_8727
  have h_le_3538 : ∀ j < 3, capped_power a Γ j ≤ k' ∧ 0 ≤ h_loc_3605 j ∧
      h_loc_3605 j + 1 / k' ≤ capped_power a Γ j * (log_residue_norm (x (distinguished_sum_index u j)) / J) := by
    intro j hj
    interval_cases j
    · refine ⟨show 1 ≤ k' by omega, show (0 : ℝ) ≤ c₀ * k by positivity, ?_⟩
      show (c₀ * k : ℝ) + 1 / k' ≤ ((1 : ℕ) : ℝ) * (log_residue_norm U / J)
      rw [Nat.cast_one, one_mul, le_div_iff₀ h_loc_16021]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv ((c₀ : ℝ) * k)) h_loc_16021.le
      linarith only [this, h_le_4829]
    · refine ⟨h_le_5654, hγ', ?_⟩
      show γ' + 1 / k' ≤ (a : ℝ) * (log_residue_norm (z (.inl u)) / J)
      rw [← mul_div_assoc, le_div_iff₀ h_loc_16021]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv γ') h_loc_16021.le
      linarith only [this, h_loc_15676]
    · refine ⟨h_le_820, show (0 : ℝ) ≤ c₀ * k + (a' + Γ) * cont_diff_at_smul_fderiv_apply by positivity, ?_⟩
      show (c₀ * k : ℝ) + (a' + Γ) * cont_diff_at_smul_fderiv_apply + 1 / k' ≤ (Γ : ℝ) * (log_residue_norm (w : 𝓞 F) / J)
      rw [log_residue_norm_nat_cast w hw1]
      exact scale_parameter_inequality h_loc_16021 h_arg_10803 h_loc_15688 h_le_761 (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_loc_13239 hr₀ hinv
  have first_period_eq : M * D * (Matrix.of mm).det ≠ 0 := mul_ne_zero (mul_ne_zero hP.modulus.1 hP.det_den_ne_zero) dif_105
  have h_le_5587 : log_residue_norm (M * D * (Matrix.of mm).det) ≤ k' * J := by
    rw [log_residue_norm_mul (mul_ne_zero hP.modulus.1 hP.det_den_ne_zero) dif_105, log_residue_norm_mul hP.modulus.1 hP.det_den_ne_zero]
    have h1 := hP.modulus.2
    have h2 := (log_residue_norm_le D).trans h_le_3096
    have h3 := (log_residue_norm_le _).trans (integral_matrix_estimate_1 number_field_polynomial_bound_holds_6 (Matrix.of mm) (B := (W + cs) * J)
        (by positivity)
      fun b j => h_le_7191 b j)
    have h4 : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h5 := mul_le_mul_of_nonneg_right polynomial_extension h_loc_16021.le
    have abv_100 : ((k : ℝ) + G g * (k + 1) + m * (W + cs) + m.factorial) * J =
        k * J + G g * ((k + 1) * J) + m * ((W + cs) * J) + m.factorial * J := by ring
    linarith only [h1, h2, h3, h4, h5, abv_100]
  have h_le_3117 : number_field_bound (G (card (parameter_index_type α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 + k')) F ≤
      ρ' * J :=
    ((special_linear _).2.2 B contains_special_linear_2).trans (hP.local_log_height.trans (mul_le_mul_of_nonneg_right h_le_462 h_loc_16021.le))
  obtain ⟨p, hp, σ', hunit, hkp, h_loc_18204⟩ := h_loc_17569 F J x rels (distinguished_sum_index u) (capped_power a Γ) h_loc_20110 h_loc_3605
    (M * D * (Matrix.of mm).det) h_le_3117 h_le_4076 h_le_8413 h_le_3538 first_period_eq h_le_5587
  have h_le_2598 : IsUnit (σ' (D * (Matrix.of mm).det)) :=
      isUnit_of_dvd_unit (map_dvd σ' ⟨M, by ring⟩) hunit
  have h_loc_14607 : IsUnit (σ' D) := isUnit_of_dvd_unit (map_dvd σ' (dvd_mul_right D _)) h_le_2598
  have h_loc_8730 : IsUnit (σ' M) := isUnit_of_dvd_unit
      (map_dvd σ' ⟨D * (Matrix.of mm).det, by ring⟩) hunit
  have h_loc_11326 : eval (σ' ∘ (z ∘ Sum.inl)) (specialize (σ' ∘ c) den) = σ' D :=
    polynomial_property_holds γ α _ _ σ' c (z ∘ Sum.inl) den
  have h_loc_8344 := witt_denominator_nonzero p _ n α β (specialize (σ' ∘ c) den) (σ' ∘ (z ∘ Sum.inl)) hn
    (by rw [h_loc_11326]; exact witt_coeff_zero_ne_of_unit h_loc_14607)
  have hK := h_loc_5765 p σ' (lt_of_le_of_lt hkk' hkp) h_loc_8730 h_loc_8344
  have h_loc_4563 : (fun q => MvPolynomial.map σ' (rels q)) =
      auxiliary_relation_polynomial (specialize (σ' ∘ c) den)
          (fun l => specialize (σ' ∘ c) (num l)) e E Subtype.val :=
    funext fun q => by
      show MvPolynomial.map σ' (specialize c (auxiliary_relation_polynomials den num e E Subtype.val q)) = _
      rw [adapted_family_specialize_comp, specialize_relation_polynomial]
  rw [h_loc_4563] at h_loc_18204
  have h_le_2138 : ∀ l, 0 ≤ h_loc_20110 l := by
    rintro (l | l)
    · exact h_le_4907 l
    · exact div_nonneg (h_loc_1131 _) h_loc_16021.le
  have h_le_6863 : ∀ b i, h_loc_20110 (.inr (.inr (.inr (b, i, true)))) ≤ cont_diff_at_smul_fderiv_apply := fun b i =>
    div_le_div_of_nonneg_right (hmm b i) h_loc_16021.le
  have house_zero_2 := hc₀ Γ k' (by omega) p α β σ μ (specialize (σ' ∘ c) den)
      (fun l => specialize (σ' ∘ c) (num l))
    e u Subtype.val h_loc_20110 γ' k cont_diff_at_smul_fderiv_apply h_loc_3605 ((bound γ α den g hden).1 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) h_le_2138 (fun l => (hP.size l).2) h_le_6863 hK le_rfl le_rfl le_rfl
        (fun l => σ' (x l)) h_loc_18204
  have h_loc_18850 : (Matrix.of fun b j => σ' (x (.inr (.inr (.inr (b, j, true)))))).det =
      σ' (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have h_loc_11066 : eval (fun l => σ' (x (.inl (.inl l)))) (specialize (σ' ∘ c) den) = σ' D := h_loc_11326
  rw [h_loc_11066, h_loc_18850, ← map_mul] at house_zero_2
  exact witt_coeff_zero_ne_of_unit h_le_2598 house_zero_2

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1.ArithmeticSpecialization

end
