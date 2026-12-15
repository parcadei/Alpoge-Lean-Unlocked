import P.ExistsPartialSpecializationLift_M83471
import P.UniformEndpointHypotheses_M64048

noncomputable section
namespace w_arith.UniformTestBounds.ValuationExtension_12
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module Filter
open scoped Classical Polynomial.Bivariate

variable {K : Type} [Field K]

def mab_100 (A : Subring K) : Filter (ValuationSubring K) where
  sets := {S | ∃ σ ∈ A, σ ≠ 0 ∧ ∀ W : ValuationSubring K, A ≤ W.toSubring → (∀ q : ℚ, (q : K) ∈ W) → σ⁻¹ ∈ W → W ∈ S}
  univ_sets := ⟨1, one_mem _, one_ne_zero, fun _ _ _ _ => trivial⟩
  sets_of_superset := fun ⟨σ, h, h0, H⟩ e => ⟨σ, h, h0, fun W a b c => e (H W a b c)⟩
  inter_sets := fun ⟨σ, h, h0, H⟩ ⟨σ', h', h_loc_23187, H'⟩ => ⟨σ * σ', mul_mem h h', mul_ne_zero h0 h_loc_23187, fun W a b c =>
    ⟨H W a b (by convert mul_mem (show σ' ∈ W from a h') c using 1; field_simp),
      H' W a b (by convert mul_mem (show σ ∈ W from a h) c using 1; field_simp)⟩⟩

structure Full_1 (𝓕 : Filter (ValuationSubring K)) : Prop where
  mem : ∀ a, ∀ᶠ W in 𝓕, a ∈ W
  rat : ∀ᶠ W in 𝓕, ∀ q : ℚ, (q : K) ∈ W

theorem full_of_is_algebraic (A : Subring K) [Algebra.IsAlgebraic A K] : Full_1 (mab_100 A) := by
  refine ⟨fun a => ?_, 1, one_mem _, one_ne_zero, fun _ _ h _ => h⟩
  obtain ⟨p, h0, h⟩ := Algebra.IsAlgebraic.isAlgebraic (R := A) a
  have i : Function.Injective (algebraMap A K) := Subtype.val_injective
  refine ⟨p.leadingCoeff, Subtype.property _, by simpa using h0, fun W hA _ hσ => ?_⟩
  refine root_eq_zero_or_mem W ((Polynomial.map_ne_zero_iff i).2 h0) (fun n => ?_) ?_ (by rw [eval_map_algebraMap, h])
  · rw [coeff_map]; exact hA (Subtype.property _)
  · rwa [leadingCoeff_map_of_injective i]

variable {𝓕 : Filter (ValuationSubring K)} (F : Full_1 𝓕)
include F

theorem Full_1.coeff (p : K[X]) : ∀ᶠ W in 𝓕, ∀ i, p.coeff i ∈ W := by
  filter_upwards [(eventually_all_finset p.support).2 fun i _ => F.mem (p.coeff i)] with W h i
  by_cases e : p.coeff i = 0
  · rw [e]; exact zero_mem _
  · exact h i (Polynomial.mem_support_iff.2 e)

theorem Full_1.eventually_coeff_coeff_mem (p : K[X][Y]) : ∀ᶠ W in 𝓕, ∀ i j, (p.coeff i).coeff j ∈ W := by
  filter_upwards [(eventually_all_finset p.support).2 fun i _ => F.coeff (p.coeff i)] with W h i j
  by_cases e : p.coeff i = 0
  · rw [e]; exact zero_mem _
  · exact h i (Polynomial.mem_support_iff.2 e) j

theorem Full_1.hypersurface_of_finite_trdeg {n : ℕ} (ρ : Fin n → K) (j : Fin n) : ∀ᶠ W in 𝓕, hypersurface_of_finite_trdeg ρ j ≤ W.toSubring := by
  filter_upwards [F.rat, eventually_all.2 fun i => F.mem (ρ i / ρ j)] with W h h'
  refine Subring.closure_le.2 ?_
  rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
  exacts [h q, h' i]

variable {L : Type} [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L] (h : GaloisReductionHypotheses) {f x : L}
include h

theorem Full_1.comp (hf : Transcendental K f) (z : L) : ∀ᶠ W in 𝓕, ∀ V ∈ exists_bounded_irreducible_cover W f, z ∈ V.V := by
  obtain ⟨H, h0, r⟩ := exists_relation_of_general_position hf z
  have i : Function.Injective (aeval f : K[X] →ₐ[K] L).toRingHom := transcendental_iff_injective.1 hf
  have analytic_at_of_local_condition : H.leadingCoeff ≠ 0 := by simpa using h0
  filter_upwards [F.rat, F.eventually_coeff_coeff_mem H, F.mem H.leadingCoeff.leadingCoeff⁻¹] with W hq hc hl V hV
  obtain ⟨-, v, -, g⟩ := (h.basic K L W hq).2.2.1 V
  have g := (g f hV).2
  refine root_eq_zero_or_mem V.V ((Polynomial.map_ne_zero_iff i).2 h0) (fun n => ?_) ?_ (by rw [← aeval_aeval_eq_eval_map, r])
  · rw [coeff_map]; exact (g _).2 (hc n)
  rw [leadingCoeff_map_of_injective i]
  change (aeval f H.leadingCoeff)⁻¹ ∈ V.V
  obtain ⟨a, e⟩ := v (aeval f H.leadingCoeff)
  have : aeval f (C a⁻¹ * H.leadingCoeff) ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_mul, map_mul, e, aeval_C, map_inv₀, map_inv₀]
    exact inv_mul_le_one_of_le₀ le_rfl zero_le
  have := mul_mem ((g _).1 this H.leadingCoeff.natDegree) hl
  rw [coeff_C_mul, coeff_natDegree, mul_inv_cancel_right₀ (by simpa using analytic_at_of_local_condition), ← V.above a⁻¹,
    ← V.V.valuation_le_one_iff, map_inv₀, map_inv₀, ← e, ← map_inv₀, V.V.valuation_le_one_iff] at this
  exact this

theorem Full_1.eventually_cover_subset (hf : Transcendental K f) (hx : Transcendental K x) : ∀ᶠ W in 𝓕, exists_bounded_irreducible_cover W f ⊆ exists_bounded_irreducible_cover W x := by
  have := finite_dimensional_adjoin_transcendental hf
  obtain ⟨d, hd⟩ := weighted_submodule_valuation_condition hf
  have d0 : d ≠ 0 := fun e => by simp [e] at hd
  filter_upwards [F.rat, F.comp h hf x, F.comp h hf (d x)⁻¹] with W hq h1 h2 V hV
  obtain ⟨c, -, b, -⟩ := h.basic K L W hq
  obtain ⟨_, -, b, -⟩ := b V
  obtain ⟨-, -, δ, -, e⟩ := h.derive K L W hq d d0 V f hV
  obtain ⟨m, e⟩ := e x (h1 V hV)
  rw [hd, div_one] at m e
  refine (b x).2 (transcendental_iff_not_mem_range.2 fun ⟨a, ha⟩ => ?_)
  have := V.reduce_prime_pow_mul m (h2 V hV)
  rw [mul_inv_cancel₀ (shifted_factor_product_ne_zero d0 hx), V.pow_succ_le_sup, e, ← ha, δ.map_algebraMap, zero_mul] at this
  exact one_ne_zero this

theorem Full_1.exists_column_choice_for_det_product (hf : Transcendental K f) (Q : PadicComplexValuation K L) (hx : Q.1 x ≤ 1) : ∀ᶠ W in 𝓕, x ∈ exists_column_choice_for_det_product W f (exists_etale_factorization_1 W Q) := by
  obtain ⟨φ, m, tr, hφ⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), Transcendental K φ ∧ Q.1 φ ≤ 1 := by
    rcases le_total (Q.1 f) 1 with e | e
    · exact ⟨f, by simp, hf, e⟩
    · exact ⟨f⁻¹, by simp, valuation_transport_cancel hf, by rw [map_inv₀]; exact inv_le_one_of_one_le₀ e⟩
  obtain ⟨w, hw, H⟩ := exists_local_integral_of_valuation_mem tr Q hφ hx
  filter_upwards [F.rat, F.comp h tr w, F.comp h tr (w * x), F.mem (Q.ev φ), F.mem (Q.ev w), F.mem (Q.ev w⁻¹)]
    with W hq h1 h2 h3 h4 h5
  obtain ⟨-, -, -, c1, c2, -⟩ := h.closure K L W hq φ tr
  have s := fun z => (((h.basic K L W hq).2.2.2.2 Q).2 z).2.1
  refine Subring.subset_closure ⟨φ, m, (s φ).2 ⟨hφ, h3⟩, w, (c2 _).2 ⟨(c1 _).2 fun P e => (H P e).1, h1⟩, ?_,
    (c2 _).2 ⟨(c1 _).2 fun P e => (H P e).2, h2⟩⟩
  have wei_121 : w ≠ 0 := fun e => by simp [e] at hw
  have a := ((exists_etale_factorization_1 W Q).valuation_le_one_iff _).2 ((s w⁻¹).2 ⟨by simp [hw], h5⟩)
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 wei_121)] at a
  exact (((exists_etale_factorization_1 W Q).valuation_le_one_iff _).2 ((s w).2 ⟨hw.le, h4⟩)).antisymm a

end w_arith.UniformTestBounds.ValuationExtension_12
