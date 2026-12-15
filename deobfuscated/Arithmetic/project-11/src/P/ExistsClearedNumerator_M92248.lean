import P.ValuationComparisonOfLinearForms_M97351
import P.ScaleJPos_M93290
import P.ListProductBoundEqSum_M01451

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith w_arith.E
open w_arith.G (FilteredNilpotentGenerators)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound one_le_list_prod_bound)

def exists_cleared_numerator {ι V : Type} (q : ℕ) (InvolutionPreservingRepresentation : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) :
    ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (InvolutionPreservingRepresentation l - e v l)

private theorem length_le_sum_map {β : Type*} (f : β → ℕ) (l : List β) (hf : ∀ b ∈ l, 1 ≤ f b) :
    l.length ≤ (l.map f).sum := by
  simpa using List.sum_le_sum (l := l) (f := fun _ => 1) (g := f) hf

theorem generator_depth_and_rule_bounds {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {T : w_arith.FiniteVariableData} {K : LevelParameters d
    T.n}
    {s : Pri_101.RationalUltrascale} {m : ℕ} (hyp : determinant_system_condition.AdmissibleScaleParameters T s m) (hQ : K.Q = 100 * m ^ 3) :
    BoundedGeneratorDepths K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
      ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
        ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q := by
  have hk := hyp.height_parameters.card
  have hm : 0 < m := hk.2.2.trans_le hyp.jet_submodule_le
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    nlinarith [Nat.mul_le_mul_left (m * m) hm]
  have h_le_6249 : T.k ≤ K.Q := hyp.jet_submodule_le.trans ((Nat.le_mul_of_pos_right m hm).trans hmm)
  refine ⟨⟨hyp.height_parameters.dep, hyp.tau_le_one_1, ?_⟩, ?_, fun r hr => ?_⟩
  · calc Fintype.card (FilteredNilpotentGenerators T.dep) ≤ Fintype.card T.ι * T.n :=
          determinant_system_condition.card_filtered_generators_le_1 T.dep T.n fun l => (hyp.height_parameters.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans hyp.jet_submodule_le) (hk.2.1.trans hyp.jet_submodule_le)
      _ ≤ K.Q := hmm
  · calc T.rules.length ≤ (T.rules.map fun r => matrix_list_prod_bound (r.K T.o)).sum :=
          length_le_sum_map _ _ fun r _ => one_le_list_prod_bound _
      _ ≤ T.k := hyp.height_parameters.size
      _ ≤ K.Q := h_le_6249
  · have h_loc_17530 := hyp.height_parameters.rule r hr
    have hK := h_loc_17530.2.1
    unfold WeightedFiniteSupport.K at hK
    rw [BoundedLatticePairs.box_principle_fold] at hK
    have hc : (SevenIndexConstraint.c r.ω r.γ : w_arith.SevenIndexConstraint T.ι T.V).AffineRelationSystem T.k :=
      ((BoundedLatticePairs.atom_satisfies_iff _ _).1 hK.1).1
    have hS : (SevenIndexConstraint.t r.z r.T r.θ : w_arith.SevenIndexConstraint T.ι T.V).AffineRelationSystem T.k :=
      (BoundedLatticePairs.atom_satisfies_iff _ _).1 (by simpa only [WeightedFiniteSupport.S] using h_loc_17530.1)
    simp only [SevenIndexConstraint.AffineRelationSystem] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have h_loc_5752 := h_loc_17530.2.2 f hf
    have ht : (SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ) : w_arith.SevenIndexConstraint T.ι T.V).AffineRelationSystem T.k :=
      ((determinant_system_condition.rule_product_bound_eq_sum_and_constraints T hyp.height_parameters r hr).2 f hf).2
    simp only [SevenIndexConstraint.AffineRelationSystem] at ht
    have h_loc_15978 : (T.k : ℝ) ≤ K.Q := by exact_mod_cast h_le_6249
    refine ⟨h_loc_5752.1, mul_nonneg h_loc_5752.2 s.period_index_pos.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left hyp.period_index_le_exp h_loc_5752.2
      _ ≤ K.Q := by linarith [hS.2.1, ht.2.2]

theorem admissible_exponent_estimate {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} (T : w_arith.FiniteVariableData) {K : LevelParameters d T.n}
    (a : PrimeTestData K T.dep T.τ) (Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
    (h : K.LargeParameterBounds) (hQ' : K.Q ^ 12 ≤ Q') (wed_100 : AdmissibleExponentData T Q' K.J a.q y e) :
    (∀ v l, e v l ≤ a.exponents_1 l) ∧ (∀ v, a.BoundedAdjointLattice (exists_cleared_numerator a.q a.exponents_1 y e v)) ∧
      exists_cleared_numerator a.q a.exponents_1 y e T.o = 0 ∧
      ∀ v ∈ T.small, integer_vector_condition K a.q a.exponents_1 (exists_cleared_numerator a.q a.exponents_1 y e v) := by
  set q : ℝ := ((a.q : ℕ) : ℝ)
  set c : ℝ := Real.exp (K.J / (K.Q : ℝ) ^ 12)
  have hq : 1 < q := Nat.one_lt_cast.2 a.q.2.one_lt
  have tan_101 : 0 < q := one_pos.trans hq
  have hQR : (K.Q : ℝ) ^ 12 ≤ Q' := by exact_mod_cast hQ'
  have h_loc_24509 : (0 : ℝ) < Q' := (h.q_pow_pos 12).trans_le hQR
  have hy : ∀ v l, |(y v l : ℝ)| ≤ q ^ e v l * c := by
    intro v l
    have h1 : w_arith.derivation_finset_prod (y v l) - e v l * Real.log q ≤ K.J / Q' := by
      rw [le_div_iff₀ h_loc_24509]
      linarith [(wed_100.adm v l).2]
    have h2 : K.J / Q' ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left h.scale_j_pos.le (h.q_pow_pos 12) hQR
    calc |(y v l : ℝ)| ≤ max 1 |(y v l : ℝ)| := le_max_right _ _
      _ = Real.exp (w_arith.derivation_finset_prod (y v l)) := by
          rw [w_arith.derivation_finset_prod, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
      _ ≤ Real.exp (e v l * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
          Real.exp_le_exp.2 (by linarith)
      _ = q ^ e v l * c := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log tan_101]
  have he : ∀ v l, e v l ≤ a.exponents_1 l := by
    intro v l
    have h1 : (e v l : ℝ) * Real.log q ≤ (T.τ l - 1 / (T.k : ℝ)) * K.J := (wed_100.adm v l).1
    have h2 : (T.τ l : ℝ) * K.J ≤ a.exponents_1 l * Real.log q := (a.tau_mul_le_log_bound l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) h.scale_j_pos.le
    have h3 : (e v l : ℝ) * Real.log q ≤ a.exponents_1 l * Real.log q := by linarith
    exact_mod_cast le_of_mul_le_mul_right h3 (Real.log_pos hq)
  refine ⟨he, fun v l => ?_, funext fun l => by simp [exists_cleared_numerator, wed_100.zero], fun v hs => ?_⟩
  · calc |((exists_cleared_numerator a.q a.exponents_1 y e v l : ℤ) : ℝ)|
        = |(y v l : ℝ)| * q ^ (a.exponents_1 l - e v l) := by
          simp [exists_cleared_numerator, q, abs_mul]
      _ ≤ q ^ e v l * c * q ^ (a.exponents_1 l - e v l) := by gcongr; exact hy v l
      _ = q ^ a.exponents_1 l * c := by rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  · have h0 : e v = 0 := wed_100.small v hs
    exact ⟨y v, fun l => by simpa [h0] using hy v l, funext fun l => by simp [exists_cleared_numerator, h0]⟩

end ExplicitBounds_1.RationalUltrascale
