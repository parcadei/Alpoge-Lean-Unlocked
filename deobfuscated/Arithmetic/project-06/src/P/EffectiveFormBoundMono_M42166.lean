import P.BihomogeneousComplexityBounds_M40798

noncomputable section
namespace w_arith.RelativeForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField Module AbcStatement_1
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.FiniteIndexData w_arith.V.SeparatingFormFamily w_arith.AllDegreesForm_1.height_bound_with_error
open Fintype (card)

private lemma square_le_majorant {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
    _ ≤ G b := hG.2 b

private lemma effective_form_bound_mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private lemma height_polynomial_bound_mono {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ}
    (h : height_polynomial_bound g q) (hg : g ≤ g') : height_polynomial_bound g' q :=
  ⟨h.1.trans hg, fun k => effective_form_bound_mono (h.2 k) hg⟩

private lemma genus_condition_mono {γ ι ζ φ : Type} {𝒜 : SeparatingFormFamily γ ι ζ φ} {g g' : ℕ} (h : invariant_family_polynomial_bounds g 𝒜)
    (hg : g ≤ g') : invariant_family_polynomial_bounds g' 𝒜 :=
  ⟨effective_form_bound_mono h.1 hg, height_polynomial_bound_mono h.2.1 hg, fun f i => height_polynomial_bound_mono (h.2.2.1 f i) hg,
    fun f => height_polynomial_bound_mono (h.2.2.2 f) hg⟩

private lemma invariant_family_estimate_mono (exists_bihomogeneous_coordinates : number_field_extension_condition_5) {γ σ ν ζ φ : Type}
    {𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ} {I : Ideal (MvPolynomial γ ℤ)} {e B B' : ℕ} {δ C r ρ : ℝ}
    (hB : B ≤ B') (h : ExplicitInequalities_1.invariant_family_estimate_1 𝒜 I e B δ C r ρ) : ExplicitInequalities_1.invariant_family_estimate_1 𝒜 I e B' δ C r ρ :=
  fun F _ _ J c t ϑ a b hs => h F J c t ϑ a b ((((exists_bihomogeneous_coordinates F).2 B).2.2 B' hB).trans hs)

private lemma degree_cost_le_iterate {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (g : ℕ) :
    G (G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2) ≤ G^[9] g := by
  have sq := square_le_majorant hG
  have mono := hG.1
  have up : ∀ x, x ≤ G x := fun x => by nlinarith [sq x]
  have two : ∀ x, 2 * x ≤ G x := fun x => by nlinarith [sq x]
  have three : ∀ x, 3 * x ≤ G x := fun x => by nlinarith [sq x]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  have mixed_anticommutator_eq_scaled_delta : g ≤ G g := up g
  have y2 : G g ≤ G (G g) := up _
  have h_le_4472 : G (G g) ≤ G (G (G g)) := up _
  have h1 : G (3 * g) ≤ G (G g) := mono (three g)
  have h2 : g + G (3 * g) ≤ G (G (G g)) := (two _).trans' (by omega)
  have h3 : G (g + G (3 * g)) ≤ G (G (G (G g))) := mono h2
  have distinguished_value_2 : G (G (G g)) ≤ G (G (G (G g))) := up _
  have h4 : 2 * g + G (g + G (3 * g)) ≤ G (G (G (G (G g)))) := (three _).trans' (by omega)
  have h5 : G (2 * g + G (g + G (3 * g))) ≤ G (G (G (G (G (G g))))) := mono h4
  have h_loc_9460 : G (G (G (G g))) ≤ G (G (G (G (G g)))) := up _
  have h_loc_14151 : G (G (G (G (G g)))) ≤ G (G (G (G (G (G g))))) := up _
  have abv_100 : G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2 ≤
      G (G (G (G (G (G (G g)))))) := (three _).trans' (by have := sq g; omega)
  exact (mono abv_100).trans (up _)

theorem arithmetic_polynomial_condition_holds_12 : bihomogeneous_arithmetic_polynomial_condition_1 := by
  intro exists_bihomogeneous_coordinates lift a G G' exists_square_parameter_configuration hsum hbase hdesc height_bound_prod γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r _
    hn hna exists_unique_adic_variable_lift himp h_lt_130 hsize hδ hC hr
  rcases isEmpty_or_nonempty φ with hφ | hφ
  · have hQ : (1 : ℝ) ≤ Q + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
    refine ⟨1, by simpa using one_le_pow₀ hQ, ?_⟩
    intro F _ _ J c t ϑ a' b'
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact (IsEmpty.false (a' w)).elim
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hsize.2.2.2 f).1, fun i => (hsize.2.2.1 f i).1⟩
  have hN : 𝒜.W.natDegree ≤ g := hsize.2.1.1
  obtain ⟨E, k', h_loc_8860, hE, hk, desc⟩ := hdesc 𝒜.W.natDegree g n k (by omega) hn
  have hb₁ : E + k' ≤ G (3 * g) := h_loc_8860.trans (exists_square_parameter_configuration.1.1 (by omega))
  obtain ⟨τ, h_loc_21296, hτ⟩ := hsum 𝒜.W.natDegree E
  obtain ⟨ℬ, hℬs, hℬ⟩ := hbase γ σ ν ζ φ 𝒜 g (2 * g + G (g + G (3 * g))) τ (by omega)
    (genus_condition_mono hsize (by omega)) (effective_form_bound_mono h_loc_21296 (by
      have := exists_square_parameter_configuration.1.1 (show 𝒜.W.natDegree + E ≤ g + G (3 * g) by omega); omega))
  have et' : ℬ.IsIntegralPlanePresentation I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, eval_polynomial_mv_polynomial]
  have imp' : ∀ (p : ℕ) [Fact p.Prime], k' < p → ∀ c, graded_configuration_bound I c → witt_family_condition ℬ p n k' e c :=
    fun p _ hp c hc =>
      desc γ σ ν ζ φ 𝒜 I τ ℬ rfl hM exists_unique_adic_variable_lift hτ hℬ p c e hc (himp p (hk.trans_lt hp) c hc)
  set g₂ := G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2 with hg₂
  have hcard : k' + e + card γ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤ g₂ := by
    simp only [Base, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unit]
    nlinarith
  have hg : g ≤ g₂ := by nlinarith
  have hδ₀ : 0 < δ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  obtain ⟨ρ, hρ, h_loc_21646⟩ := height_bound_prod γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e g₂ Q δ C r
    (by simp [hℬ.trivial]) hn hna et' imp' hcard (genus_condition_mono hℬs (by omega))
    (hδ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hδ₀.le))
    (hC.trans (by exact_mod_cast hg)) hr
  have hG : G g₂ ≤ G' g := (degree_cost_le_iterate exists_square_parameter_configuration.1 g).trans (exists_square_parameter_configuration.2 g)
  refine ⟨ρ, ?_, lift γ σ ν ζ φ 𝒜 I g E τ ℬ e (G' g) δ C r ρ hE exists_unique_adic_variable_lift hτ hℬ
    (invariant_family_estimate_mono exists_bihomogeneous_coordinates hG h_loc_21646)⟩
  have h_le_1312 : 0 < ρ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [pow_pos (by positivity : (0 : ℝ) < Q + 2) (G g₂)]
  calc (1 : ℝ) ≤ (Q + 2) ^ G g₂ * ρ := hρ
    _ ≤ (Q + 2) ^ G' g * ρ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) hG) h_le_1312.le

end w_arith.RelativeForm_1
