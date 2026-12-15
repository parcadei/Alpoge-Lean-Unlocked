import P.InvariantSiegelFamily_M72022
import P.ContDiffAtComplexLinearApply_M39456
import P.FgAdjoinAndIsTranscendenceBasis_M33594
set_option autoImplicit false

namespace ValuedFieldExtensions_3.EmbeddingParameters
open MvPolynomial IntermediateField Filter ValuedFieldExtensions_6 E291425
noncomputable section
variable {σ : RationalUltrascale} {τ τ' : Type}

def exists_ball_eventually_regular {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a : τ → MvPolynomial τ' R) (x : τ' → L) : τ → L := fun j => aeval x (a j)
theorem homogeneous_family_smul_pow {k L : Type} [Field k] [CommRing L] [Algebra k L] {a : τ → MvPolynomial τ' k} {d : ℕ} (h : ∀ j, (a j).IsHomogeneous d)
    (c : L) (x : τ' → L) : exists_ball_eventually_regular a (c • x) = c ^ d • exists_ball_eventually_regular a x := funext fun j => aeval_smul_of_is_homogeneous_3 (h j) c x
theorem aeval_substitution_eq_aeval_bind {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a : τ → MvPolynomial τ' R) (x : τ' → L) (G : MvPolynomial τ R) :
    aeval (exists_ball_eventually_regular a x) G = aeval x (bind₁ a G) := (aeval_bind₁ x a G).symm
theorem homogeneous_ideal_vanishes_smul {k L : Type} [Field k] [CommRing L] [Algebra k L] {I : Ideal (MvPolynomial τ k)} (h : Hom I) {x : τ → L}
    (hx : ∀ G ∈ I, aeval x G = 0) (c : L) : ∀ G ∈ I, aeval (c • x) G = 0 := fun G g => by
  rw [← sum_homogeneousComponent G, map_sum]
  exact Finset.sum_eq_zero fun m _ => by rw [aeval_smul_of_is_homogeneous_3 (homogeneousComponent_isHomogeneous m G), hx _ (h G g m), mul_zero]

def optional_place_transition (p : MvPolynomial τ σ.Q) (i : σ.I) : MvPolynomial τ base_field := ∑ α ∈ p.support, monomial α (σ.rep (p.coeff α) i)
def exists_finite_level_representatives (x : τ → σ.Q) (i : σ.I) : τ → base_field := fun j => σ.rep (x j) i
theorem eventually_rep_coeff (p : MvPolynomial τ σ.Q) (α : τ →₀ ℕ) : ∀ᶠ i in σ.U, σ.rep (p.coeff α) i = (optional_place_transition p i).coeff α := by
  classical
  simp only [optional_place_transition, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · exact .of_forall fun _ => rfl
  · rw [notMem_support_iff.1 h]; exact σ.zero_section_action
theorem homogeneous_option_lift {p : MvPolynomial τ σ.Q} {d : ℕ} (h : p.IsHomogeneous d) (i : σ.I) : (optional_place_transition p i).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun _ a => isHomogeneous_monomial _ (by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n))
theorem eventually_rep_aeval (p : MvPolynomial τ σ.Q) (x : τ → σ.Q) : ∀ᶠ i in σ.U, σ.rep (aeval x p) i = aeval (exists_finite_level_representatives x i) (optional_place_transition p i) := by
  have e : ∀ a : σ.Q, Germ.coeRingHom (σ.U : Filter σ.I) (σ.rep a) = a := σ.coe_rep
  refine (σ.eventually_rep_eq (a := aeval x p) (f := ∑ α ∈ p.support, σ.rep (p.coeff α) * ∏ j ∈ α.support, σ.rep (x j) ^ α j) ?_).mono fun i h => ?_
  · change _ = Germ.coeRingHom (σ.U : Filter σ.I) _
    simp only [map_sum, map_mul, map_prod, map_pow, e]
    rw [aeval_def, eval₂_eq]; rfl
  · rw [h, optional_place_transition, map_sum]
    simp only [aeval_monomial, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]; rfl
theorem eventually_regular_place_transition [Finite τ] (a : τ → MvPolynomial τ' σ.Q) (x : τ' → σ.Q) :
    ∀ᶠ i in σ.U, exists_finite_level_representatives (exists_ball_eventually_regular a x) i = exists_ball_eventually_regular (fun j => optional_place_transition (a j) i) (exists_finite_level_representatives x i) :=
  (eventually_all.2 fun j => eventually_rep_aeval (a j) x).mono fun _ h => funext h
theorem eventually_representatives_smul [Finite τ] (c : σ.Q) (x : τ → σ.Q) : ∀ᶠ i in σ.U, exists_finite_level_representatives (c • x) i = σ.rep c i • exists_finite_level_representatives x i :=
  (eventually_all.2 fun j => σ.submodule_limit_model_mul c (x j)).mono fun _ h => funext h
theorem induced_element_map (D : FermionicVacuumRelations σ) (j) : (D.F j).IsHomogeneous D.δ := fun α h => by_contra fun n => by
  obtain ⟨i, a, b⟩ := ((D.lim j α).and (σ.eventually_rep_eq_zero ((D.F j).coeff α))).exists
  exact h (b.1 (a.trans (by_contra fun e => n (D.homogeneous_entries i j e))))
theorem decomposition_coeff_scale (D : FermionicVacuumRelations σ) : ∀ᶠ i in σ.U, D.f i = fun j => optional_place_transition (D.F j) i := by
  refine (eventually_all.2 fun j => (eventually_all_finite (Finsupp.finite_of_degree_le D.δ)).2 fun α _ =>
    (D.lim j α).and (eventually_rep_coeff (D.F j) α)).mono fun i h => funext fun j => MvPolynomial.ext _ _ fun α => ?_
  by_cases e : α.degree = D.δ
  · exact (h j α e.le).1.symm.trans (h j α e.le).2
  · exact ((D.homogeneous_entries i j).coeff_eq_zero e).trans ((homogeneous_option_lift (induced_element_map D j) i).coeff_eq_zero e).symm
theorem eventually_rep_linear_apply (D : FermionicVacuumRelations σ) (x : Fin (D.M + 1) → σ.Q) : ∀ᶠ i in σ.U, exists_finite_level_representatives (cont_diff_at_complex_linear_apply D.F x) i = cont_diff_at_complex_linear_apply (D.f i) (exists_finite_level_representatives x i) := by
  filter_upwards [decomposition_coeff_scale D, eventually_regular_place_transition D.F x] with i a b
  rw [a]; exact b
theorem exists_eventually_representative [Finite τ] (z : σ.I → τ → base_field) : ∃ x : τ → σ.Q, ∀ᶠ i in σ.U, exists_finite_level_representatives x i = z i :=
  ⟨fun j => ((fun i => z i j : σ.I → base_field) : σ.Q), (eventually_all.2 fun j => σ.eventually_rep_mk_eq fun i => z i j).mono fun _ h => funext h⟩
theorem map_eval_two_eq_projection [Finite τ] {Φ : σ.I → (τ → base_field) → Prop} (h : ∀ x : τ → σ.Q, ∀ᶠ i in σ.U, Φ i (exists_finite_level_representatives x i)) : ∀ᶠ i in σ.U, ∀ z, Φ i z := by
  have : ∀ i, ∃ z, Φ i z → ∀ z', Φ i z' := fun i => by
    by_cases a : ∀ z', Φ i z'
    · exact ⟨0, fun _ => a⟩
    · obtain ⟨z, a⟩ := not_forall.1 a
      exact ⟨z, fun b => (a b).elim⟩
  choose z hz using this
  obtain ⟨x, hx⟩ := exists_eventually_representative z
  filter_upwards [h x, hx] with i a b
  exact hz i (b ▸ a)
theorem mem_of_determinant_product_equations [Finite τ] (I : Ideal (MvPolynomial τ σ.Q)) :
    ∃ V : σ.I → Set (τ → base_field), ∀ x : τ → σ.Q, I ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q x ↔ ∀ᶠ i in σ.U, exists_finite_level_representatives x i ∈ V i := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian I
  refine ⟨fun i => {z | ∀ g ∈ s, aeval z (optional_place_transition g i) = 0}, fun x => Submodule.span_le.trans
    (Iff.trans (forall₂_congr fun g _ => ?_) (eventually_all_finset s).symm)⟩
  have e : ∀ᶠ i in σ.U, aeval (exists_finite_level_representatives x i) (optional_place_transition g i) = 0 ↔ aeval x g = 0 := by
    filter_upwards [eventually_rep_aeval g x, σ.eventually_rep_eq_zero (aeval x g)] with i a b
    rwa [← a]
  exact ⟨fun h => e.mono fun _ a => a.2 h, fun h => let ⟨_, a, b⟩ := (h.and e).exists; b.1 a⟩
theorem exp_bound_of_based_comparison {k : Type} [Field k] (V : Set (τ' → k)) (f' : (τ' → k) → τ' → k) (f : (τ → k) → τ → k) (a : (τ' → k) → τ → k) {δ d : ℕ}
    (hf : ∀ (c : k) y, f (c • y) = c ^ δ • f y) (ha : ∀ (c : k) x, a (c • x) = c ^ d • a x)
    (h : ∀ z ∈ V, f' z ∈ V ∧ ∃ c : k, c ≠ 0 ∧ a (f' z) = c • f (a z)) {z} (hz : z ∈ V) {m n : ℕ} {c : k}
    (e : f'^[n] z = c • f'^[m] z) : ∃ c' : k, f^[n] (a z) = c' • f^[m] (a z) := by
  have l : ∀ n, f'^[n] z ∈ V ∧ ∃ c : k, c ≠ 0 ∧ a (f'^[n] z) = c • f^[n] (a z) := fun n => by
    induction n with
    | zero => exact ⟨hz, 1, one_ne_zero, (one_smul _ _).symm⟩
    | succ n ih =>
      obtain ⟨v, c, c0, e⟩ := ih
      obtain ⟨v', c', c1, e'⟩ := h _ v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨v', c' * c ^ δ, mul_ne_zero c1 (pow_ne_zero _ c0), by rw [e', e, hf, mul_smul]⟩
  obtain ⟨-, p, p0, hp⟩ := l n
  obtain ⟨-, q, -, hq⟩ := l m
  exact ⟨p⁻¹ * (c ^ d * q), by rw [mul_smul, mul_smul, ← hq, ← ha, ← e, hp, inv_smul_smul₀ p0]⟩
theorem annihilation_preserved_by_coordinate_map (D : FermionicVacuumRelations σ) {x : Fin (D.M + 1) → σ.Q} (h : D.I ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q x) : D.I ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q (cont_diff_at_complex_linear_apply D.F x) := fun G g =>
  (aeval_substitution_eq_aeval_bind D.F x G).trans (h (D.maps G g))
theorem exists_proportional_evaluation (D D' : FermionicVacuumRelations σ) (a : Fin (D.M + 1) → OrthogonalTripotentDecomposition D'.M σ.Q) {d : ℕ} (ha : ∀ j, (a j).IsHomogeneous d)
    (h : ∀ x : Fin (D'.M + 1) → σ.Q, D'.I ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q x → ∃ c : σ.Q, c ≠ 0 ∧ exists_ball_eventually_regular a (cont_diff_at_complex_linear_apply D'.F x) = c • cont_diff_at_complex_linear_apply D.F (exists_ball_eventually_regular a x)) {x} (hx : x ∈ D'.P)
    (h0 : exists_ball_eventually_regular a x ≠ 0) (h1 : D.I ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q (exists_ball_eventually_regular a x)) (h2 : ∀ j, ArithmeticProjectorData (exists_ball_eventually_regular a x j)) : exists_ball_eventually_regular a x ∈ D.P := by
  obtain ⟨V, hV⟩ := mem_of_determinant_product_equations D'.I
  have E : ∀ᶠ i in σ.U, ∀ z ∈ V i, cont_diff_at_complex_linear_apply (D'.f i) z ∈ V i ∧ ∃ c : base_field, c ≠ 0 ∧
      exists_ball_eventually_regular (fun j => optional_place_transition (a j) i) (cont_diff_at_complex_linear_apply (D'.f i) z) = c • cont_diff_at_complex_linear_apply (D.f i) (exists_ball_eventually_regular (fun j => optional_place_transition (a j) i) z) :=
    map_eval_two_eq_projection fun x => Ultrafilter.eventually_imp.2 fun v => by
      have v := (hV x).2 v
      obtain ⟨c, c0, e⟩ := h x v
      filter_upwards [(hV _).1 (annihilation_preserved_by_coordinate_map D' v), eventually_rep_linear_apply D' x, eventually_regular_place_transition a (cont_diff_at_complex_linear_apply D'.F x), eventually_regular_place_transition a x, eventually_rep_linear_apply D (exists_ball_eventually_regular a x),
        eventually_representatives_smul c (cont_diff_at_complex_linear_apply D.F (exists_ball_eventually_regular a x)), σ.eventually_rep_eq_zero c] with i e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq h_loc_14860
      rw [← e2, ← spe_100, ← finite_prime_condition_of_max_valuation_diff, ← integral_polynomial_hypothesis_of_aux_conditions]
      exact ⟨e1, _, fun z => c0 (h_loc_14860.1 z), by rw [e, eval_zero_combination_eq_sq]⟩
  refine ⟨h0, h1, h2, ?_⟩
  filter_upwards [E, (hV x).1 hx.2.1, hx.2.2.2, eventually_regular_place_transition a x] with i e1 e2 ⟨m, n, c, exi_136, spe_100⟩ finite_prime_condition_of_max_valuation_diff
  obtain ⟨c', e⟩ := exp_bound_of_based_comparison (V i) _ _ _ (homogeneous_family_smul_pow (D.homogeneous_entries i)) (homogeneous_family_smul_pow fun j => homogeneous_option_lift (ha j) i) e1 e2 spe_100
  rw [← finite_prime_condition_of_max_valuation_diff] at e
  exact ⟨m, n, c', exi_136, e⟩

theorem arithmetic_projector_rat_cast (q : ℚ) : ArithmeticProjectorData (q : σ.Q) := (σ.submodule_limit_of_constant q).mono fun _ h => ⟨q, by rwa [map_ratCast] at h⟩
theorem projector_data_add_single {a b : σ.Q} (h : ArithmeticProjectorData a) (h' : ArithmeticProjectorData b) : ArithmeticProjectorData (a + b) := by
  filter_upwards [h, h', σ.submodule_limit_model_add a b] with i ⟨p, e⟩ ⟨q, e'⟩ e2
  exact ⟨p + q, by rw [e2, e, e', Rat.cast_add]⟩
theorem arithmetic_projector_mul {a b : σ.Q} (h : ArithmeticProjectorData a) (h' : ArithmeticProjectorData b) : ArithmeticProjectorData (a * b) := by
  filter_upwards [h, h', σ.submodule_limit_model_mul a b] with i ⟨p, e⟩ ⟨q, e'⟩ e2
  exact ⟨p * q, by rw [e2, e, e', Rat.cast_mul]⟩
theorem inverse_entry_projector_estimate {a : σ.Q} (h : ArithmeticProjectorData a) : ArithmeticProjectorData a⁻¹ := by
  filter_upwards [h, σ.submodule_limit_model_inv_1 a] with i ⟨p, e⟩ e2
  exact ⟨p⁻¹, by rw [e2, e, Rat.cast_inv]⟩
theorem local_period_chart_neg {a : σ.Q} (h : ArithmeticProjectorData a) : ArithmeticProjectorData (-a) := by simpa using arithmetic_projector_mul (arithmetic_projector_rat_cast (-1)) h
theorem sum_filtration_increments_smul (D : FermionicVacuumRelations σ) {x} (hx : x ∈ D.P) {c : σ.Q} (c0 : c ≠ 0) (r : ArithmeticProjectorData c) : c • x ∈ D.P := by
  have e : ∀ y : Fin (D.M + 1) → σ.Q, exists_ball_eventually_regular (fun j => C c * X j) y = c • y := fun y => funext fun j => by simp [exists_ball_eventually_regular]
  have := exists_proportional_evaluation D D (fun j => C c * X j) (fun j => (isHomogeneous_X _ j).C_mul c) (fun y _ => ⟨c * (c ^ D.δ)⁻¹,
    mul_ne_zero c0 (inv_ne_zero (pow_ne_zero _ c0)), by
      rw [e, e, mul_smul]
      exact congrArg _ ((eq_inv_smul_iff₀ (pow_ne_zero _ c0)).2 (homogeneous_family_smul_pow (induced_element_map D) c y).symm)⟩) hx
  rw [e] at this
  exact this (smul_ne_zero c0 hx.1) (homogeneous_ideal_vanishes_smul D.hom hx.2.1 c) fun j => arithmetic_projector_mul r (hx.2.2.1 j)
theorem normalize_coordinate_mem (D : FermionicVacuumRelations σ) {x} (hx : x ∈ D.P) {j} (h : x j ≠ 0) : (x j)⁻¹ • x ∈ D.P ∧ ((x j)⁻¹ • x) j = 1 :=
  ⟨sum_filtration_increments_smul D hx (inv_ne_zero h) (inverse_entry_projector_estimate (hx.2.2.1 j)), inv_mul_cancel₀ h⟩
theorem affine_height_comp_le [Fintype τ] [Fintype τ'] (x : τ → base_field) (g : τ' → τ) : affineHeight_1 (x ∘ g) ≤ affineHeight_1 x :=
  (affine_height_embedding_1 (translated_modular_norm.gen x) fun i => ⟨x (g i), translated_modular_norm.coordinate_mem_generated_field x _⟩).trans_le
    (div_le_div_of_nonneg_right (Height.logHeight_comp_le g fun i => (⟨x i, translated_modular_norm.coordinate_mem_generated_field x i⟩ : (translated_modular_norm.gen x).F)) (Nat.cast_nonneg _))
theorem normalized_coordinates_of_degree_bound (B : ℝ) : {a : base_field | (∃ q : ℚ, a = q) ∧ affineHeight_1 ![1, a] ≤ B}.Finite := by_contra fun h => by
  let e := Set.Infinite.natEmbedding _ h
  obtain ⟨m, n, exi_136, c, hc⟩ := DerivationEmbeddingInvariance.exists_proportional_of_bounded_height ⟨⊥, inferInstance⟩ (fun n => ![1, (e n).1])
    (fun n => Fin.forall_fin_two.2 ⟨one_mem _, by obtain ⟨q, hq⟩ := (e n).2.1; exact hq ▸ SubfieldClass.ratCast_mem _ q⟩)
    (fun n z => one_ne_zero (congrFun z 0)) B fun n => (e n).2.2
  have c1 : (1 : base_field) = c * 1 := congrFun hc 0
  have c2 : (e m).1 = c * (e n).1 := congrFun hc 1
  exact exi_136 (e.injective (Subtype.ext (by rw [c2, ← mul_one c, ← c1, one_mul])))

end
end ValuedFieldExtensions_3.EmbeddingParameters
