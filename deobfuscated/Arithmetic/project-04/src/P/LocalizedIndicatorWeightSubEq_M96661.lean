import P.FgAdjoinAndIsTranscendenceBasis_M33594
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

namespace RationalUltrascale
variable (σ : RationalUltrascale) {ι : Type} [Fintype ι]
def coordinate_neighborhood : Type := {q : σ.I → local_approximation_bound // ∀ N : ℕ, 0 < N → ∀ᶠ i in σ.U, (q i).v N = 1}
def quotient_valuation_subring (q : σ.coordinate_neighborhood) : ValuationSubring σ.Q := (σ.valuation_le_iff_eventually_scaled q.1).choose
theorem quotient_valuation_subring_over_base (q : σ.coordinate_neighborhood) : Over base_field (σ.quotient_valuation_subring q) := (σ.valuation_le_iff_eventually_scaled q.1).choose_spec.1
theorem quotient_valuation_le_iff_eventually (q : σ.coordinate_neighborhood) (x y : σ.Q) : (σ.quotient_valuation_subring q).valuation x ≤ (σ.quotient_valuation_subring q).valuation y ↔
    ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) ≤ (q.1 i).v (σ.rep y i) := ((σ.valuation_le_iff_eventually_scaled q.1).choose_spec.2 x y).trans ⟨fun ⟨N, hN, h⟩ =>
    (h.and (q.2 N hN)).mono fun i h => by simpa [h.2] using h.1, fun h => ⟨1, one_pos, by simpa using h⟩⟩
theorem quotient_valuation_mem_iff (q : σ.coordinate_neighborhood) (x : σ.Q) : ((σ.quotient_valuation_subring q).valuation x = 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) = 1) ∧
    ((σ.quotient_valuation_subring q).valuation x < 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) < 1) ∧
    (x ∈ σ.quotient_valuation_subring q ↔ ∀ᶠ i in σ.U, σ.rep x i ∈ (q.1 i).1) := by
  have h1 : (σ.quotient_valuation_subring q).valuation x ≤ 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) ≤ 1 := by
    rw [← map_one (σ.quotient_valuation_subring q).valuation, quotient_valuation_le_iff_eventually]
    exact eventually_congr (σ.exists_submodule_limit_model_1.mono fun i h => by rw [h, map_one])
  have h2 : 1 ≤ (σ.quotient_valuation_subring q).valuation x ↔ ∀ᶠ i in σ.U, 1 ≤ (q.1 i).v (σ.rep x i) := by
    rw [← map_one (σ.quotient_valuation_subring q).valuation, quotient_valuation_le_iff_eventually]
    exact eventually_congr (σ.exists_submodule_limit_model_1.mono fun i h => by rw [h, map_one])
  refine ⟨by simp only [le_antisymm_iff, eventually_and, h1, h2], by simp only [← not_le, h2, Ultrafilter.eventually_not], ?_⟩
  simpa only [ValuationSubring.valuation_le_one_iff] using h1
theorem eventually_sup_valuation_eq (q : σ.coordinate_neighborhood) (a : ι → σ.Q) : ∃ x, sup_coordinate_valuation (σ.quotient_valuation_subring q) a = (σ.quotient_valuation_subring q).valuation x ∧
    ∀ᶠ i in σ.U, sup_coordinate_valuation (q.1 i).1 (fun j => σ.rep (a j) i) = (q.1 i).v (σ.rep x i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, by simp [sup_coordinate_valuation]; rfl, σ.zero_section_action.mono fun i h => by simp [sup_coordinate_valuation, h]; rfl⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => (σ.quotient_valuation_subring q).valuation (a j)
  exact ⟨a j, le_antisymm (Finset.sup_le fun j _ => hj j)
    (Finset.le_sup (f := fun j => (σ.quotient_valuation_subring q).valuation (a j)) (Finset.mem_univ j)),
    (eventually_all.2 fun j' => (σ.quotient_valuation_le_iff_eventually q _ _).1 (hj j')).mono fun i h => le_antisymm (Finset.sup_le fun j _ => h j)
      (Finset.le_sup (f := fun j => (q.1 i).v (σ.rep (a j) i)) (Finset.mem_univ j))⟩
theorem eventually_sup_valuation_le {ι' : Type} [Fintype ι'] (q : σ.coordinate_neighborhood) (a : ι → σ.Q) (b : ι' → σ.Q) (x : σ.Q) :
    sup_coordinate_valuation (σ.quotient_valuation_subring q) a ≤ (σ.quotient_valuation_subring q).valuation x * sup_coordinate_valuation (σ.quotient_valuation_subring q) b ↔ ∀ᶠ i in σ.U,
      sup_coordinate_valuation (q.1 i).1 (fun j => σ.rep (a j) i) ≤ (q.1 i).v (σ.rep x i) * sup_coordinate_valuation (q.1 i).1 fun j => σ.rep (b j) i := by
  obtain ⟨a', h1, h2⟩ := σ.eventually_sup_valuation_eq q a
  obtain ⟨b', h3, h4⟩ := σ.eventually_sup_valuation_eq q b
  rw [h1, h3, ← map_mul, quotient_valuation_le_iff_eventually]
  exact eventually_congr ((h2.and (h4.and (σ.submodule_limit_model_mul x b'))).mono fun i h => by rw [h.1, h.2.1, h.2.2, map_mul])
def quotient_coord (q : σ.coordinate_neighborhood) : σ.Q := ((fun i => ((q.1 i).exi_103 : base_field) : σ.I → base_field) : σ.Q)
theorem exists_field_of_eventual_membership (q : σ.coordinate_neighborhood) : ∃ E : IntermediateField base_field σ.Q, ∀ a, a ∈ E ↔ ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).PeriodIsogenyData := ⟨{
    carrier := {a | ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).PeriodIsogenyData}
    mul_mem' := fun {a b} ha hb => ((σ.submodule_limit_model_mul a b).and (Eventually.and ha hb)).mono fun i h => h.1 ▸ mul_mem h.2.1 h.2.2
    add_mem' := fun {a b} ha hb => ((σ.representative_ring_identities a b 0 0).and (Eventually.and ha hb)).mono fun i h =>
      h.1.1 ▸ add_mem h.2.1 h.2.2
    algebraMap_mem' := fun c => (exists_pos_nat_mem_of_valuation_eq_one c).elim fun N hN => ((σ.representative_ring_identities 0 0 c 0).and (q.2 N hN.1)).mono fun i h =>
      h.1.2.2.2.2.1.symm ▸ hN.2 _ h.2
    inv_mem' := fun a ha => ((σ.representative_ring_identities a a 0 0).and ha).mono fun i h => h.1.2.2.1 ▸ inv_mem h.2 }, fun _ => Iff.rfl⟩
def coordinate_intermediate_field_1 (q : σ.coordinate_neighborhood) : IntermediateField base_field σ.Q := (σ.exists_field_of_eventual_membership q).choose
theorem mem_quotient_set_iff (q : σ.coordinate_neighborhood) (a) : a ∈ σ.coordinate_intermediate_field_1 q ↔ ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).PeriodIsogenyData := (σ.exists_field_of_eventual_membership q).choose_spec a
def matrix_sequence_hom (s : Set σ.coordinate_neighborhood) : ℝ≥0∞ :=
  ⨅ (T : σ.I → Set local_approximation_bound) (_ : ∀ q ∈ s, ∀ᶠ i in σ.U, q.1 i ∈ T i), σ.valuation_aggregate_1 fun i => continuous_at_gram_of_coordinates (T i)
theorem matrix_sequence_bound_of_pointwise {s : Set σ.coordinate_neighborhood} (T : σ.I → Set local_approximation_bound) (h : ∀ q ∈ s, ∀ᶠ i in σ.U, q.1 i ∈ T i) :
    σ.matrix_sequence_hom s ≤ σ.valuation_aggregate_1 fun i => continuous_at_gram_of_coordinates (T i) := iInf₂_le T h
theorem matrix_sequence_bound {s : Set σ.coordinate_neighborhood} (T : σ.I → Set local_approximation_bound) (h : ∀ q : σ.coordinate_neighborhood, (∀ᶠ i in σ.U, q.1 i ∈ T i) → q ∈ s) :
    (σ.valuation_aggregate_1 fun i => continuous_at_gram_of_coordinates (T i)) ≤ σ.matrix_sequence_hom s := by
  refine le_iInf₂ fun T' hT' => ?_
  by_cases e : ∀ n : ℕ, ∀ᶠ i in σ.U, ∃ O : local_approximation_bound, O ∈ T i ∧ O ∉ T' i ∧ ∀ N : ℕ, 0 < N → N ≤ n → O.v N = 1
  · obtain ⟨q, hq⟩ := σ.exists_rational_shift_diagonal _ (fun n n' i O l h => ⟨h.1, h.2.1, fun N h0 hN => h.2.2 N h0 (hN.trans l)⟩) e
    obtain ⟨i, h1, h2⟩ := ((hq 0).and (hT' _ (h ⟨q, fun N hN => (hq N).mono fun i h => h.2.2 N hN le_rfl⟩
      ((hq 0).mono fun i h => h.1)))).exists
    exact (h1.2.1 h2).elim
  obtain ⟨n, hn⟩ := not_forall.1 e
  refine (σ.valuation_functional_mono (g := fun i => continuous_at_gram_of_coordinates (T' i) + continuous_at_gram_of_coordinates {O | O.v (n.factorial : base_field) ≠ 1})
    ((Ultrafilter.eventually_not.2 hn).mono fun i h => (gram_coordinate_bound_mono fun O hO => ?_).trans (measure_union_le_1 _ _))).trans_eq ?_
  · refine or_iff_not_imp_left.2 fun h' e => h ⟨O, hO, h', fun N h0 hN => ?_⟩
    exact ((O.1.valuation_le_one_iff _).2 (natCast_mem _ N)).eq_or_lt.resolve_right fun l =>
      ((O.galois_action_on_roots_of_unity.2 _).2 (((O.galois_action_on_roots_of_unity.2 N).1 l).trans (Nat.dvd_factorial h0 hN))).ne e
  · rw [weight_add_2, σ.normalized_limit_const (measure_nonunit_places_ne_top n.factorial_pos), add_zero]
theorem matrix_sequence_empty : σ.matrix_sequence_hom ∅ = 0 := le_zero_iff.1 ((σ.matrix_sequence_bound_of_pointwise (fun _ => ∅) fun _ h => h.elim).trans_eq
  (by rw [measure_empty_eq_zero]; exact σ.normalized_limit_const ENNReal.zero_ne_top))
theorem matrix_sequence_hom_mono (s s' : Set σ.coordinate_neighborhood) (h : s ⊆ s') : σ.matrix_sequence_hom s ≤ σ.matrix_sequence_hom s' := le_iInf₂ fun T hT => σ.matrix_sequence_bound_of_pointwise T fun q hq => hT q (h hq)
theorem matrix_sequence_union_le_add (s s' : Set σ.coordinate_neighborhood) : σ.matrix_sequence_hom (s ∪ s') ≤ σ.matrix_sequence_hom s + σ.matrix_sequence_hom s' := by
  conv_rhs => simp only [matrix_sequence_hom, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun T' h' => le_iInf₂ fun T h => (σ.matrix_sequence_bound_of_pointwise (fun i => T i ∪ T' i) fun q hq => hq.elim
    (fun e => (h q e).mono fun _ => .inl) fun e => (h' q e).mono fun _ => .inr).trans ?_
  rw [← weight_add_2]
  exact σ.valuation_functional_mono (.of_forall fun i => measure_union_le_1 _ _)
theorem complement_membership_measure (a : σ.Q) : σ.matrix_sequence_hom {q | a ∉ σ.coordinate_intermediate_field_1 q} = σ.exists_integral_tuple_nonvanishing a := by
  have e : ∀ q : σ.coordinate_neighborhood, a ∉ σ.coordinate_intermediate_field_1 q ↔ ∀ᶠ i in σ.U, q.1 i ∈ {O : local_approximation_bound | σ.rep a i ∉ O.PeriodIsogenyData} := fun q =>
    (not_congr (σ.mem_quotient_set_iff q a)).trans Ultrafilter.eventually_not.symm
  rw [exists_integral_tuple_nonvanishing, padic_limit_eq_of_congruent]
  simp only [height_eq_exceptional_measure]
  exact le_antisymm (σ.matrix_sequence_bound_of_pointwise _ fun q => (e q).1) (σ.matrix_sequence_bound _ fun q => (e q).2)
theorem eventually_rep_quotient_coord (q : σ.coordinate_neighborhood) : ∀ᶠ i in σ.U, σ.rep (σ.quotient_coord q) i = (q.1 i).exi_103 := σ.eventually_rep_mk_eq _
theorem quotient_valuation_le_coordinate (q : σ.coordinate_neighborhood) : σ.quotient_coord q ≠ 0 ∧ (σ.quotient_valuation_subring q).valuation (σ.quotient_coord q) < 1 ∧
    ∀ a ∈ σ.coordinate_intermediate_field_1 q, (σ.quotient_valuation_subring q).valuation a < 1 → (σ.quotient_valuation_subring q).valuation a ≤ (σ.quotient_valuation_subring q).valuation (σ.quotient_coord q) := by
  refine ⟨fun e => ?_, (σ.quotient_valuation_mem_iff q _).2.1.2 ((σ.eventually_rep_quotient_coord q).mono fun i h => h ▸ ((q.1 i).galois_action_on_roots_of_unity.2 _).2 dvd_rfl),
    fun a ha h => (σ.quotient_valuation_le_iff_eventually q _ _).2 (((σ.eventually_rep_quotient_coord q).and (((σ.mem_quotient_set_iff q a).1 ha).and ((σ.quotient_valuation_mem_iff q _).2.1.1 h))).mono
      fun i h => h.1 ▸ (q.1 i).local_simple_root_criterion.1 _ h.2.1 h.2.2)⟩
  obtain ⟨i, h1, h2⟩ := ((σ.eventually_rep_quotient_coord q).and σ.zero_section_action).exists
  exact Nat.cast_ne_zero.2 (q.1 i).galois_action_on_roots_of_unity.1.ne_zero (by rw [← h1, e, h2])
theorem mem_of_unit_derivative (q : σ.coordinate_neighborhood) (χ : Polynomial σ.Q) (a) (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ σ.coordinate_intermediate_field_1 q ∧ χ.coeff i ∈ σ.quotient_valuation_subring q)
    (h0 : χ.eval a = 0) (h1 : (σ.quotient_valuation_subring q).valuation (χ.derivative.eval a) = 1) : a ∈ σ.coordinate_intermediate_field_1 q := by
  obtain ⟨p, h2, h3⟩ := σ.eventually_coeff_eq_representative χ
  have h4 := (eventually_all_finset χ.support).2 fun n _ =>
    ((σ.mem_quotient_set_iff q _).1 (hc n).1).and ((σ.quotient_valuation_mem_iff q _).2.2.1 (hc n).2)
  refine (σ.mem_quotient_set_iff q a).2 ?_
  filter_upwards [h2, h3 a, h4, (σ.quotient_valuation_mem_iff q _).1.1 h1, σ.exists_submodule_limit_model_1, σ.zero_section_action] with i h2 h3 h4 h5 e1 e0
  refine (q.1 i).local_simple_root_criterion.2 (p i) _ ?_ (fun n => ?_) (by rw [← h3.1, h0, e0]) (h3.2 ▸ h5)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, h2.1]
    rcases h2.2 χ.natDegree with h | h <;> rw [hm.coeff_natDegree] at h
    exacts [(one_ne_zero h.2).elim, h.2.trans e1]
  · rcases h2.2 n with h | h
    exacts [h.1 ▸ ⟨zero_mem _, zero_mem _⟩, h.2 ▸ h4 n h.1]
theorem complex_polynomial_ideal_degree_condition.localized_indicator_weight_sub_eq {σ : RationalUltrascale} {a : σ.Q} {D : ℕ} (h : σ.complex_polynomial_ideal_degree_condition a D) : 1 ≤ D := h.exists.elim fun _ h =>
  (minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic _).isIntegral).trans_le h
theorem eventually_induction (Φ : σ.I → ℕ → Prop) (h0 : ∀ᶠ i in σ.U, Φ i 0)
    (h : ∀ m : σ.I → ℕ, (∀ᶠ i in σ.U, Φ i (m i)) → ∀ᶠ i in σ.U, Φ i (m i + 1)) (n : σ.I → ℕ) :
    ∀ᶠ i in σ.U, Φ i (n i) := by
  by_contra e
  have : ∀ᶠ i in σ.U, ∃ m, Φ i m ∧ ¬ Φ i (m + 1) := (h0.and (Ultrafilter.eventually_not.2 e)).mono fun i h =>
    by_contra fun e => h.2 (Nat.rec h.1 (fun m hm => by_contra fun e' => e ⟨m, hm, e'⟩) (n i))
  obtain ⟨m, hm⟩ := this.choice
  exact ((h m (hm.mono fun _ h => h.1)).and hm).exists.elim fun _ h => h.2.2 h.1
theorem _root_.ValuedFieldExtensions_6.Over.valuation_base_unit {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} (h : Over k O)
    {c : k} (hc : c ≠ 0) : O.valuation (algebraMap k Ω c) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 (h c)) ?_
  have := (O.valuation_le_one_iff _).2 (h c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 hc)))] at this
theorem _root_.ValuedFieldExtensions_6.Over.exists_prime_of_valuation {k Ω τ : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} (h : Over k O)
    {y : τ → Ω} (hy : ∀ i, y i ∈ O) : ∃ p : Ideal (MvPolynomial τ k), p.IsPrime ∧ ∀ P, O.valuation (aeval y P) ≤ 1 ∧
      (P ∈ p ↔ O.valuation (aeval y P) < 1) ∧ (P ∉ p ↔ O.valuation (aeval y P) = 1) := by
  have m : ∀ P : MvPolynomial τ k, aeval y P ∈ O := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact h c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy i)
  refine ⟨(IsLocalRing.maximalIdeal O).comap ((aeval y : _ →ₐ[k] Ω).toRingHom.codRestrict O m), inferInstance, fun P => ?_⟩
  have l := (O.valuation_le_one_iff _).2 (m P)
  have e := O.valuation_lt_one_iff ⟨_, m P⟩
  exact ⟨l, e, (not_congr e).trans (not_lt.trans ⟨l.antisymm, fun e => e.ge⟩)⟩
theorem rep_iterate_eq (S : DerivationEmbeddingInvariance base_field) (x) (n : σ.I → ℕ) : ∀ᶠ i in σ.U, (fun j => σ.rep (σ.mem_of_iterate_smul_relation S x n j) i) = S.cont_diff_at_complex_linear_apply^[n i] x :=
  (eventually_all.2 fun j => σ.eventually_rep_mk_eq fun i => S.cont_diff_at_complex_linear_apply^[n i] x j).mono fun _ h => funext h
theorem quotient_iterate_valuation_eq_one (S : DerivationEmbeddingInvariance base_field) (x) (n : σ.I → ℕ) (q : σ.coordinate_neighborhood) (hx : S.point_set_condition x) : sup_coordinate_valuation (σ.quotient_valuation_subring q) (σ.mem_of_iterate_smul_relation S x n) = 1 := by
  have e : ∀ m, sup_coordinate_valuation (σ.quotient_valuation_subring q) (σ.mem_of_iterate_smul_relation S x m) = 1 ↔ ∀ᶠ i in σ.U, sup_coordinate_valuation (q.1 i).1 (S.cont_diff_at_complex_linear_apply^[m i] x) = 1 := fun m => by
    obtain ⟨a, h1, h2⟩ := σ.eventually_sup_valuation_eq q (σ.mem_of_iterate_smul_relation S x m)
    rw [h1, (σ.quotient_valuation_mem_iff q a).1]
    exact eventually_congr ((h2.and (σ.rep_iterate_eq S x m)).mono fun i h => by rw [← h.1, h.2])
  refine (e n).2 (σ.eventually_induction (fun i m => sup_coordinate_valuation (q.1 i).1 (S.cont_diff_at_complex_linear_apply^[m] x) = 1) ((e fun _ => 0).1 ?_) (fun m h =>
    (e fun i => m i + 1).1 ?_) n)
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (S.dense_aeval_ne_zero hx 0)
    exact le_antisymm (Finset.sup_le fun j _ => ((σ.quotient_valuation_subring q).valuation_le_one_iff _).2 (σ.quotient_valuation_subring_over_base q (x j)))
      (((σ.quotient_valuation_subring_over_base q).valuation_base_unit hj).ge.trans (Finset.le_sup (f := fun j => (σ.quotient_valuation_subring q).valuation (σ.mem_of_iterate_smul_relation S x (fun _ => 0) j))
        (Finset.mem_univ j)))
  · rw [← map_iterate_eq_succ, (S.exists_lift_preserving_sup_valuation (σ.iterate_satisfies_evaluation S hx.1 m) _ (σ.quotient_valuation_subring_over_base q)).1, (e m).2 h, one_pow]
theorem exists_unit_evaluation_1 (S : DerivationEmbeddingInvariance base_field) (x) (n : σ.I → ℕ) (D) (q : σ.coordinate_neighborhood) (hx : S.point_set_condition x) (hD : S.is_metric_interpolant D) (h : S.embedded_point_condition D) :
    ∃ P ∈ D, (σ.quotient_valuation_subring q).valuation (aeval (σ.mem_of_iterate_smul_relation S x n) P) = 1 := by
  have hS : S.SublatticeShiftAndTailConditions := fun p hp h => (Nat.cast_ne_zero.2 hp.ne_zero h).elim
  choose G hG using fun D : Ideal S.R => (IsNoetherian.noetherian D : D.FG)
  choose p hp hp' using fun m => (σ.quotient_valuation_subring_over_base q).exists_prime_of_valuation (y := σ.mem_of_iterate_smul_relation S x m) fun j => ((σ.quotient_valuation_subring q).valuation_le_one_iff _).1
    ((Finset.le_sup (f := fun j => (σ.quotient_valuation_subring q).valuation (σ.mem_of_iterate_smul_relation S x m j)) (Finset.mem_univ j)).trans_eq (σ.quotient_iterate_valuation_eq_one S x m q hx))
  have e : ∀ m, (∀ D ∈ {D | S.is_metric_interpolant D ∧ S.embedded_point_condition D}, ¬ D ≤ p m) ↔ ∀ᶠ i in σ.U, ∀ D ∈ {D | S.is_metric_interpolant D ∧ S.embedded_point_condition D},
      ∃ P ∈ (G D : Set S.R), (q.1 i).v (aeval (S.cont_diff_at_complex_linear_apply^[m i] x) P) = 1 := fun m => by
    rw [eventually_all_finite (S.finite_embedded_interpolants hS)]
    refine forall₂_congr fun D _ => ?_
    rw [Ultrafilter.eventually_exists_mem_iff (G D).finite_toSet]
    conv_lhs => rw [← hG D, Submodule.span_le, Set.not_subset]
    refine exists_congr fun P => and_congr_right' (((hp' m P).2.2.trans (σ.quotient_valuation_mem_iff q _).1).trans (eventually_congr ?_))
    exact ((σ.exists_submodule_model_bound _ P).and (σ.rep_iterate_eq S x m)).mono fun i h => by rw [h.1, h.2]
  have := (e n).2 (σ.eventually_induction (fun i m => ∀ D ∈ {D | S.is_metric_interpolant D ∧ S.embedded_point_condition D}, ∃ P ∈ (G D : Set S.R),
    (q.1 i).v (aeval (S.cont_diff_at_complex_linear_apply^[m] x) P) = 1) ((e fun _ => 0).1 fun D hD l => ?_) (fun m h =>
      (e fun i => m i + 1).1 fun D hD l => ?_) n) D ⟨hD, h⟩
  · obtain ⟨P, h1, h2⟩ := Set.not_subset.1 this
    exact ⟨P, h1, (hp' n P).2.2.1 h2⟩
  · obtain ⟨P, h1, h2⟩ := S.exists_mem_interpolant_eval_ne_zero hx hD.1 hD.2
    refine (hp' _ P).2.2.2 ?_ (l h1)
    rw [← (σ.quotient_valuation_subring_over_base q).valuation_base_unit h2]
    exact congrArg _ (comp_aeval_apply x (Algebra.ofId base_field σ.Q) P).symm
  · obtain ⟨D', h1, h2, h3⟩ := S.exists_embedded_interpolant_below hS (hp m) (fun P hP => (hp' m P).2.1.2 (by
      rw [RingHom.mem_ker.1 (σ.iterate_satisfies_evaluation S hx.1 m hP), map_zero]; exact zero_lt_one)) hD.1 hD.2 fun P hP =>
        Ideal.mem_comap.2 ((hp' m _).2.1.2 (by
          rw [aeval_bind₁]; exact (congrArg (fun y => (σ.quotient_valuation_subring q).valuation (aeval y P)) (σ.map_iterate_eq_succ S x m)).trans_lt
            ((hp' _ P).2.1.1 (l hP))))
    exact (e m).2 h D' ⟨h1, h2⟩ h3

section
variable {ι' B κ : Type} [Fintype ι'] [Fintype B] [Fintype κ]
def valuation_family_bound (j : B → σ.Q) (u : B → κ → σ.Q) (c : ℝ≥0∞) : Prop := ∃ f : σ.I → ℝ,
  (∀ᶠ i in σ.U, embedding_family_bound (fun β => σ.rep (j β) i) (fun β k => σ.rep (u β k) i) (f i)) ∧ σ.uniform_bound_of_projective_generators f ≤ c
theorem valuation_condition_one_1 : σ.valuation_family_bound (fun _ : Unit => 1) (fun _ (_ : Unit) => 1) 0 := ⟨fun _ => 0, σ.exists_submodule_limit_model_1.mono fun i h => by simpa only [h] using unit_log_bound,
  by simp [uniform_bound_of_projective_generators]⟩
theorem valuation_condition_of_arbitrarily_small {j : B → σ.Q} {u : B → κ → σ.Q} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → σ.valuation_family_bound j u (ENNReal.ofReal ε * c)) : σ.valuation_family_bound j u 0 := by
  obtain ⟨f, hf⟩ := σ.exists_rational_shift_diagonal (fun n i (x : ℝ) => embedding_family_bound (fun β => σ.rep (j β) i) (fun β k => σ.rep (u β k) i) x ∧
    ∀ m ≤ n, (m + 1 : ℝ) * x ≤ 1 * σ.J i + 0) (fun n n' i x l h => ⟨h.1, fun m hm => h.2 m (hm.trans l)⟩) fun n => by
      have c0 := c.toReal_nonneg
      obtain ⟨f, h1, h2⟩ := h (1 / ((n + 1) * (c.toReal + 1))) (by positivity)
      have h3 : σ.uniform_bound_of_projective_generators f < ENNReal.ofReal (1 / (n + 1)) := h2.trans_lt (by
        conv_lhs => rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal c0]
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [n.cast_nonneg (α := ℝ)])
      filter_upwards [h1, σ.eventually_le_of_normalized_bound_lt h3, σ.tendsto_div_zero_of_mul_lt_denominator.eventually_ge_atTop 0] with i h1 h3 h4
      refine ⟨f i, h1, fun m hm => ?_⟩
      have : (m + 1 : ℝ) * (1 / (n + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_succ hm
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ m + 1)]
  refine ⟨f, (hf 0).mono fun _ h => h.1, not_lt.1 fun l => ?_⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt l.ne' ENNReal.one_ne_top
  have := σ.filter_weight_le_of_eventually_le (by positivity) zero_le_one ((hf n).mono fun _ h => h.2 n le_rfl)
  rw [projective_generator_bound_eq_one, ENNReal.ofReal_one, one_mul] at this
  refine hn.not_ge (le_trans (mul_le_mul_left ?_ _) this)
  rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith)
theorem valuation_cover_criterion {a : ι → σ.Q} (b : ι' → σ.Q) (ha : a ≠ 0) {j : B → σ.Q} {u : B → κ → σ.Q} {c : ℝ≥0∞}
    (hc : σ.valuation_family_bound j u c) (r M n : ℕ) {g : σ.Q} (hg : g ≠ 0) (s s' : Set σ.coordinate_neighborhood)
    (h0 : ∀ O : ValuationSubring σ.Q, Over base_field O → ∃ β, O.valuation g * sup_coordinate_valuation O a ≤ O.valuation (j β) ^ r * sup_coordinate_valuation O b ^ n)
    (h1 : ∀ q ∉ s', ∃ β, (∀ k, (σ.quotient_valuation_subring q).valuation (u β k) = 1) ∧
      (σ.quotient_valuation_subring q).valuation g * sup_coordinate_valuation (σ.quotient_valuation_subring q) a ≤ (σ.quotient_valuation_subring q).valuation (j β) ^ r * sup_coordinate_valuation (σ.quotient_valuation_subring q) b ^ n)
    (h2 : ∀ q ∈ s, ∃ β, (σ.quotient_valuation_subring q).valuation g * sup_coordinate_valuation (σ.quotient_valuation_subring q) a ≤
      (σ.quotient_valuation_subring q).valuation (j β) ^ r * (σ.quotient_valuation_subring q).valuation (σ.quotient_coord q) ^ (r + M) * sup_coordinate_valuation (σ.quotient_valuation_subring q) b ^ n) :
    σ.recursive_weight_bound a + M * σ.matrix_sequence_hom s ≤ n * σ.recursive_weight_bound b + r * c + r * σ.matrix_sequence_hom s' := by
  obtain ⟨τ, _, b', e1, -, e2⟩ := σ.affine_height_scaling b n
  simp only [← e1, ← sup_coordinate_valuation_smul _ g, ← map_pow, ← map_mul] at h0 h1 h2
  rw [← σ.torsion_update_identity a hg]
  replace ha := smul_ne_zero hg ha
  generalize g • a = a at h0 h1 h2 ha
  obtain ⟨N, hN, ht⟩ := σ.transfer a b' _ h0
  obtain ⟨f, hf, hc⟩ := hc
  have rj := eventually_all.2 fun β => σ.submodule_limit_model_pow (j β) r
  have m := σ.valuation_functional_mono ((ht.and (hf.and (rj.and ((σ.eventually_ne_zero_of_meromorphic_germ ha).and e2)))).mono fun i ⟨ht, hf, rj, ha, e2⟩ =>
    (infinite_place_power_estimate (b := fun j => σ.rep (b' j) i) ha hf r M N hN (by simpa only [rj] using ht.1)
      (by simpa only [rj] using ht.2)).trans (add_le_add_left (ENNReal.ofReal_add_le.trans (add_le_add_left
        (ENNReal.ofReal_add_le.trans_eq (congrArg₂ (· + ·) ((congrArg _ e2).trans (ENNReal.ofReal_mul n.cast_nonneg))
          (ENNReal.ofReal_mul r.cast_nonneg))) _)) _))
  rw [weight_add_2, weight_add_2, weight_add_2, weight_add_2, σ.valuation_functional_const_mul (natCast_ne_top _), σ.valuation_functional_const_mul (natCast_ne_top _),
    σ.valuation_functional_const_mul ofReal_ne_top, σ.valuation_functional_const_mul ofReal_ne_top, σ.normalized_limit_const ofReal_ne_top, add_zero, ← padic_limit_eq_of_congruent, ← padic_limit_eq_of_congruent, ← padic_limit_eq_of_congruent,
    ofReal_natCast, ofReal_natCast] at m
  refine (add_le_add_right (mul_le_mul_right (σ.matrix_sequence_bound_of_pointwise _ fun q hq => ?_) _) _).trans (m.trans (add_le_add
    (add_le_add_right (mul_le_mul_right hc _) _) (mul_le_mul_right (σ.matrix_sequence_bound _ fun q hq => by_contra fun e => ?_) _)))
  · obtain ⟨β, h⟩ := h2 q hq
    filter_upwards [(σ.eventually_sup_valuation_le q _ _ _).1 h, σ.submodule_limit_model_mul (j β ^ r) (σ.quotient_coord q ^ (r + M)), rj, σ.submodule_limit_model_pow (σ.quotient_coord q) (r + M),
      σ.eventually_rep_quotient_coord q] with i h e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff
    exact ⟨β, by rwa [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff] at h⟩
  · obtain ⟨β, hu, h⟩ := h1 q e
    obtain ⟨i, h, hq, e2, hu⟩ := (((σ.eventually_sup_valuation_le q _ _ _).1 h).and (hq.and (rj.and
      (eventually_all.2 fun k => (σ.quotient_valuation_mem_iff q _).1.1 (hu k))))).exists
    exact hq ⟨β, hu, by rwa [e2] at h⟩
end
theorem mul_bad_place_weight_le_height (a : ι → σ.Q) (i : ι) (M : ℕ) (h : a i ≠ 0) : M * σ.matrix_sequence_hom {q | (σ.quotient_valuation_subring q).valuation (a i) ≤
    (σ.quotient_valuation_subring q).valuation (σ.quotient_coord q) ^ M * sup_coordinate_valuation (σ.quotient_valuation_subring q) a} ≤ σ.recursive_weight_bound a := by
  have l : ∀ O : ValuationSubring σ.Q, O.valuation (a i) ≤ sup_coordinate_valuation O a := fun O =>
    Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)
  have v : ∀ O : ValuationSubring σ.Q, sup_coordinate_valuation O (fun _ : Unit => (1 : σ.Q)) = 1 := fun O => by simp [sup_coordinate_valuation]
  simpa [recursive_weight_const_eq_zero] using σ.valuation_cover_criterion (a := fun _ : Unit => 1) a (fun e => one_ne_zero (congrFun e ())) σ.valuation_condition_one_1 0 M 1 h
    _ ∅ (fun O _ => ⟨(), by simpa [v] using l O⟩) (fun q _ => ⟨(), by simpa [v] using l _⟩)
    fun q (hq : q ∈ {q | (σ.quotient_valuation_subring q).valuation (a i) ≤ (σ.quotient_valuation_subring q).valuation (σ.quotient_coord q) ^ M * sup_coordinate_valuation (σ.quotient_valuation_subring q) a}) =>
      ⟨(), by simpa [v] using hq⟩

structure ConjugateIntegralOrder : Type 1 where
  P : Type
  O : P → ValuationSubring σ.Q
  ϖ : P → σ.Q
  PeriodIsogenyData : P → IntermediateField base_field σ.Q
  mass : Set P → ℝ≥0∞
  exists_level_compatible_map : ∀ q, Over base_field (O q)
  uniformizer_ne_zero_2 : ∀ q, ϖ q ≠ 0
  uniformizer_valuation_lt_one_1 : ∀ q, (O q).valuation (ϖ q) < 1
  discrete : ∀ q, ∀ a ∈ PeriodIsogenyData q, (O q).valuation a < 1 → (O q).valuation a ≤ (O q).valuation (ϖ q)
  parabolic_factorization_criterion : ∀ q (χ : Polynomial σ.Q) (a), χ.Monic → (∀ i, χ.coeff i ∈ PeriodIsogenyData q ∧ χ.coeff i ∈ O q) → χ.eval a = 0 →
    (O q).valuation (χ.derivative.eval a) = 1 → a ∈ PeriodIsogenyData q
  empty : mass ∅ = 0
  mono : ∀ s s', s ⊆ s' → mass s ≤ mass s'
  union : ∀ s s', mass (s ∪ s') ≤ mass s + mass s'
  exceptional_mass_le : ∀ a, mass {q | a ∉ PeriodIsogenyData q} ≤ σ.exists_integral_tuple_nonvanishing a
  mul_local_degree_le_card : ∀ a D, σ.complex_polynomial_ideal_degree_condition a D → σ.exists_integral_tuple_nonvanishing a ≤ D * mass {q | a ∉ PeriodIsogenyData q}
  zero : ∀ (ι : Type) [Fintype ι] (a : ι → σ.Q) (i : ι) (M : ℕ), a i ≠ 0 →
    M * mass {q | (O q).valuation (a i) ≤ (O q).valuation (ϖ q) ^ M * sup_coordinate_valuation (O q) a} ≤ σ.recursive_weight_bound a
  eventually_common_zero_condition : ∀ (S : DerivationEmbeddingInvariance base_field) (x) (n : σ.I → ℕ) (D) (q), S.point_set_condition x → S.is_metric_interpolant D → S.embedded_point_condition D →
    ∃ P ∈ D, (O q).valuation (aeval (σ.mem_of_iterate_smul_relation S x n) P) = 1
  prim : ∀ (S : DerivationEmbeddingInvariance base_field) (x) (n : σ.I → ℕ) (q), S.point_set_condition x → sup_coordinate_valuation (O q) (σ.mem_of_iterate_smul_relation S x n) = 1

def auxiliary_quartic_bounds : σ.ConjugateIntegralOrder where
  P := σ.coordinate_neighborhood
  O := σ.quotient_valuation_subring
  ϖ := σ.quotient_coord
  PeriodIsogenyData := σ.coordinate_intermediate_field_1
  mass := σ.matrix_sequence_hom
  exists_level_compatible_map := σ.quotient_valuation_subring_over_base
  uniformizer_ne_zero_2 q := (σ.quotient_valuation_le_coordinate q).1
  uniformizer_valuation_lt_one_1 q := (σ.quotient_valuation_le_coordinate q).2.1
  discrete q := (σ.quotient_valuation_le_coordinate q).2.2
  parabolic_factorization_criterion := σ.mem_of_unit_derivative
  empty := σ.matrix_sequence_empty
  mono := σ.matrix_sequence_hom_mono
  union := σ.matrix_sequence_union_le_add
  exceptional_mass_le a := (σ.complement_membership_measure a).le
  mul_local_degree_le_card a D h := by rw [σ.complement_membership_measure a]; exact le_mul_of_one_le_left' (by exact_mod_cast h.localized_indicator_weight_sub_eq)
  zero _ _ a i M h := σ.mul_bad_place_weight_le_height a i M h
  eventually_common_zero_condition := σ.exists_unit_evaluation_1
  prim := σ.quotient_iterate_valuation_eq_one

theorem measure_union_le_card_mul (s : ι → Set σ.coordinate_neighborhood) (c : ℝ≥0∞) (h : ∀ i, σ.matrix_sequence_hom (s i) ≤ c) : σ.matrix_sequence_hom (⋃ i, s i) ≤ Fintype.card ι * c := by
  classical
  have : ∀ t : Finset ι, σ.matrix_sequence_hom (⋃ i ∈ t, s i) ≤ t.card * c := fun t => by
    induction t using Finset.induction_on with
    | empty => simp [matrix_sequence_empty]
    | insert i t hi ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (σ.matrix_sequence_union_le_add _ _).trans (add_le_add (h i) ih)
  simpa using this Finset.univ
theorem exceptional_set_measure_zero (s : ι → σ.Q) (h : ∀ i, σ.projective_point_field_condition (s i)) : σ.matrix_sequence_hom {q | ∃ i, s i ∉ σ.coordinate_intermediate_field_1 q} = 0 := by
  rw [Set.setOf_exists]
  simpa using σ.measure_union_le_card_mul _ 0 fun i => ((σ.complement_membership_measure (s i)).trans (h i).2.1).le
theorem exceptional_coordinate_measure_le (s : ι → σ.Q) (h : ∀ a ∈ exists_intermediate_field_with_indep_generators s, σ.projective_point_field_condition a) (h0 : ∀ i, s i ≠ 0) :
    σ.matrix_sequence_hom {q | ∃ i, (σ.quotient_valuation_subring q).valuation (s i) ≠ sup_coordinate_valuation (σ.quotient_valuation_subring q) s} ≤ Fintype.card ι * σ.recursive_weight_bound s := by
  rw [Set.setOf_exists]
  refine σ.measure_union_le_card_mul _ _ fun i => ?_
  have h1 := σ.mul_bad_place_weight_le_height s i 1 (h0 i)
  rw [Nat.cast_one, one_mul, ← add_zero (σ.matrix_sequence_hom _), ← σ.exceptional_set_measure_zero (fun j => s i / s j) fun j => h _ ⟨i, j, rfl⟩] at h1
  refine (σ.matrix_sequence_hom_mono _ _ fun q hq => or_iff_not_imp_right.2 fun e => ?_).trans ((σ.matrix_sequence_union_le_add _ _).trans h1)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => (σ.quotient_valuation_subring q).valuation (s i)
  have p := zero_lt_iff.2 ((map_ne_zero (σ.quotient_valuation_subring q).valuation).2 (h0 j))
  have := (σ.quotient_valuation_le_coordinate q).2.2 (s i / s j) (not_not.1 fun e' => e ⟨j, e'⟩) (by
    rw [map_div₀, div_lt_one₀ p, ← hj]
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => (σ.quotient_valuation_subring q).valuation (s i)) (Finset.mem_univ i)) hq)
  rwa [map_div₀, div_le_iff₀ p, ← hj, ← pow_one ((σ.quotient_valuation_subring q).valuation (σ.quotient_coord q))] at this
theorem exceptional_set_measure_zero_1 (s : ι → σ.Q) (h : ∀ i, σ.projective_point_field_condition (s i)) : σ.matrix_sequence_hom {q | ∃ i, s i ∉ σ.coordinate_intermediate_field_1 q} = 0 := σ.exceptional_set_measure_zero s h
end RationalUltrascale

end
end ValuedFieldExtensions_6
