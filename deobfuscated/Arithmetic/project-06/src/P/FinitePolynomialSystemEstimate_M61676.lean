module

public import P.TendstoFstUltrafilter_M98904
public import P.EventFunctionalMono_M43777

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

namespace UltrafilterScale
open FinitePrimeMeasures
variable {R : UltrafilterScale} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem filtered_model_lift_of_exp_bound {Z : prime_residue_family} {z} {V : τ → prime_residue_family} (h : R.locus_weight_bound Z z) (l : ∀ β i, Loc (V β i)) (hi : R.joint_vs_product_residue_error Z V)
    (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.rooted_direction_relation (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.locus_weight_bound (fun i ω => Z i ω + f i fun β => V β i ω) z ∧ R.joint_vs_product_residue_error (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨h_loc_24168, hz, -⟩ := approx_uniform_iff.1 h
  have h_loc_5738 := fun i => PrimeLocalAnalysis.Loc.wei_100 fun β => l β i
  refine PairedFrameCondition.locus_and_residue_of_valuation ?_ (fun i => ((h_loc_24168 i).exi_114 (h_loc_5738 i)).comp fun c => c.1 + f i c.2) l hz
  refine is_big_o_of_nonneg_of_eventually_le (IsBigO.add (paired_frame_of_residue_condition h hi) (IsBigO.add (admissible_error_const_div (2 * |C|)) hb)) (fun _ => measure_weight_nonneg_1 _ _) ?_
  filter_upwards [eventually_index_pos] with i blo_104
  refine (valuation_weight_le_joint (h_loc_24168 i) (h_loc_5738 i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans (le_of_eq ?_)
  rw [abs_div, abs_mul, abs_of_pos blo_104, abs_of_pos (Real.exp_pos _)]
  congr 2
  field_simp
theorem filtered_model_exponential_bound [DecidableEq σ] {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ} (h : R.prime_residue_bounds Z z) (α : σ)
    (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.rooted_direction_relation (fun i ω => f i fun β => Z β i ω) fun i => C * Real.exp (z α i) / R.J i) :
    R.prime_residue_bounds (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.residue_families_compatible Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := Function.Embedding.subtype _
  let g : ℕ → ({β // β ≠ α} → ℤ) → ℤ := fun i v => f i fun β => if hβ : β = α then 0 else v ⟨β, hβ⟩
  have hg : ∀ i ω, (g i fun β => (Z ∘ e) β i ω) = f i fun β => Z β i ω := fun i ω =>
    hf i fun β hβ => dite_eq_right hβ
  have h₁ := filtered_model_lift_of_exp_bound (h.specialization_add_smul α) (V := Z ∘ e) (fun β i => h.1 _ i) (h.residue_condition_of_avoiding_index α e fun β => β.2) g
    (by simpa only [hg] using hb)
  simp only [hg] at h₁
  have h₂ := ((h.comp e).option h₁.1 h₁.2).comp (Equiv.optionSubtypeNe α).symm.toEmbedding
  have h₃ : R.prime_residue_bounds (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α
    · simp [hβ]
    · simp [hβ, e]
    · simp [hβ]
    · simp [hβ, e]
  exact ⟨h₃, h.residue_compatible_of_uniformization h₃⟩
theorem residue_family_growth_estimate {Z₁ Z₀ : prime_residue_family} {z} {V : τ → prime_residue_family} (l₁ : ∀ i, Loc (Z₁ i)) (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i))
    (hz : R.max_valuation_eq_pow_mul_max_valuation z) (u : ℕ → ℕ) (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((exists_threshold_for_log_bound (z i - Real.log (u i))).prod (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod
        (IntegralFieldRealization.map fun ω β => V β i ω))) :
    R.locus_weight_bound (algebraic_relation_of_cofinite_specializations u • Z₁ + Z₀) z ∧ R.joint_vs_product_residue_error (algebraic_relation_of_cofinite_specializations u • Z₁ + Z₀) V := by
  refine PairedFrameCondition.locus_and_residue_of_valuation ?_ (fun i => ((l₁ i).exi_114 (l₀ i)).comp fun c => u i * c.1 + c.2) l hz
  refine is_big_o_of_nonneg_of_eventually_le (IsBigO.add h (admissible_error_of_exp_bound (hu.mono fun _ h => h.2))) (fun _ => measure_weight_nonneg_1 _ _) ?_
  filter_upwards [hu] with i hu
  have := probability_integer_pair_measure (z i) hu.1
  exact (local_probability_bound ((l₁ i).exi_114 (l₀ i)) (PrimeLocalAnalysis.Loc.wei_100 fun β => l β i) _ _ fun c => (u i : ℤ) * c.1 + c.2).trans
    (add_le_add le_rfl (mapped_measure_error_le _ hu.1))
theorem prime_residue_bounds.bounded_doubled_coordinates {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) : R.PeriodIsogenyData Z fun α => R.hom_100 (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.admissible_error_sequence fun i => valuation_bound_weighted_family ((exists_threshold_for_log_bound (z α i)).map fun x => x % (Q α i : ℤ)) (integer_measure (Q α i)) := fun α => by
    rcases hQ α with hQ | hQ
    · simp only [hQ, Pi.one_apply, Nat.cast_one, map_mod_one, weighted_family_self]
      exact isBigO_zero _ _
    · exact is_big_o_of_nonneg_of_eventually_le (admissible_error_of_exp_bound (eventually_mul_le_exp (h.2.1 α) (h1 α) (hE α) hQ)) (fun _ => measure_weight_nonneg_1 _ _)
        (Eventually.of_forall fun i => residue_measure_error_le _ (h1 α i))
  refine is_big_o_of_nonneg_of_eventually_le (IsBigO.add h.2.2 (IsBigO.sum (s := Finset.univ) fun α _ => hα α)) (fun _ => measure_weight_nonneg_1 _ _)
    (Eventually.of_forall fun i => ?_)
  exact (product_measure_le_weighted_bound (fun α => h.1 α i) _ (fun α => by exact_mod_cast h1 α i) _).trans
    (add_le_add le_rfl ((weighted_valuation_le_sum _ _ fun α => h1 α i).trans_eq (by rw [Finset.sum_apply])))
theorem PeriodIsogenyData.comp {Z : σ → prime_residue_family} {t} (h : R.PeriodIsogenyData Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) : R.PeriodIsogenyData (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  let Q' : σ → ℕ → ℕ := Function.extend e Q 1
  have combine_arithmetic_bounds : ∀ β, Q' (e β) = Q β := fun β => e.injective.extend_apply _ _ β
  have h_mem_2233 : ∀ α, (∃ β, α = e β) ∨ Q' α = 1 := fun α => by
    by_cases hα : ∃ β, e β = α
    · exact Or.inl (hα.imp fun _ => Eq.symm)
    · exact Or.inr (Function.extend_apply' _ _ _ hα)
  have h_loc_21736 : ∀ α i, 1 ≤ Q' α i := fun α i => by
    rcases h_mem_2233 α with ⟨β, rfl⟩ | hα
    · rw [combine_arithmetic_bounds]
      exact h1 β i
    · simp [hα]
  have h' := h Q' h_loc_21736 (fun α => ?_) fun α => ?_
  · refine is_big_o_of_nonneg_of_eventually_le h' (fun _ => measure_weight_nonneg_1 _ _) (Eventually.of_forall fun i => ?_)
    have := fun α => is_probability_measure_of_one_le (u := Q' α i) (by exact_mod_cast h_loc_21736 α i)
    have hle := valuation_bound_of_probability ((PrimeLocalAnalysis.Loc.wei_100 fun α => l α i).comp fun x α => x α % (Q' α i : ℤ)) (fun x β => x (e β))
      (Measure.pi fun α => integer_measure (Q' α i))
    rw [map_pi_embedding] at hle
    simpa only [Function.comp_def, combine_arithmetic_bounds] using hle
  · rcases h_mem_2233 α with ⟨β, rfl⟩ | hα
    · rw [combine_arithmetic_bounds]
      exact hE β
    · rw [hα]
      exact finite_family_count_const 1
  · rcases h_mem_2233 α with ⟨β, rfl⟩ | hα
    · rw [combine_arithmetic_bounds]
      exact hQ β
    · exact Or.inl hα
theorem exists_residue_bound_extension {X Y X₂ Y₂ : prime_residue_family} {x y} (h : R.prime_residue_bounds ![X, Y] ![x, y]) (h₂ : R.prime_residue_bounds ![X₂, Y₂] ![x, y])
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.SubmodulePreorder Q X X₂) :
    ∃ X₃, R.prime_residue_bounds ![X₃, Y] ![x, y] ∧ R.prime_residue_bounds ![X₃, Y₂] ![x, y] ∧ R.SubmodulePreorder Q X X₃ ∧ R.SubmodulePreorder Q X₃ X₂ := by
  have prime_level : ∀ i, Loc (X i) := h.1 0
  have prime_exponent : ∀ i, Loc (Y i) := h.1 1
  have h_loc_5788 : ∀ i, Loc (X₂ i) := h₂.1 0
  have h_loc_14213 : ∀ i, Loc (Y₂ i) := h₂.1 1
  have hx : R.max_valuation_eq_pow_mul_max_valuation x := h.2.1 0
  have l : ∀ α i, Loc (![X, Y, X₂, Y₂] α i) := fun α => by fin_cases α <;> assumption
  obtain ⟨W, hW, hi⟩ := scaled_box_comparison l hx
  have has_lift := (approx_uniform_iff.1 hW).1
  have key : ∀ {A B : prime_residue_family}, R.prime_residue_bounds ![A, B] ![x, y] →
      (∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (A i ω, fun _ : Unit => B i ω)) IntegralFieldRealization) →
      R.prime_residue_bounds ![fun i ω => Q i * (W i ω / Q i) + A i ω % Q i, B] ![x, y] := fun {A B} hAB hind => by
    have hj : PairedFrameCondition R A x fun _ : Unit => B := paired_frame_of_residue_condition (hAB.specialization_add_smul 0) (hAB.residue_condition_of_avoiding_index 0 (fun _ => 1) (by simp))
    have hn := admissible_error_of_exp_bound (hQ.mono fun _ h => h.2)
    have h₃ := residue_family_growth_estimate (Z₁ := fun i ω => W i ω / Q i) (Z₀ := fun i ω => A i ω % Q i) (V := fun _ : Unit => B)
      (fun i => (has_lift i).comp (· / (Q i : ℤ))) (fun i => (hAB.1 0 i).comp (· % (Q i : ℤ))) (fun _ => hAB.1 1) hx Q hQ
      (is_big_o_of_nonneg_of_eventually_le (((approx_uniform_iff.1 hW).2.2.add hn).add (IsBigO.add hj hn)) (fun _ => measure_weight_nonneg_1 _ _)
        (hQ.mono fun i hQ => quotient_remainder_weight_bound (has_lift i) (hAB.1 0 i) ((hAB.1 1 i).comp fun b _ => b) (x i) hQ.1 (hind i)))
    exact prime_residue_bounds_pair_1 h₃.1 (hAB.specialization_add_smul 1) h₃.2
  have c₁ := key h fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 0, fun _ : Unit => v 1))
    measurable_id Measurable.of_discrete
  have c₂ := key h₂ fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 2, fun _ : Unit => v 3))
    measurable_id Measurable.of_discrete
  have orbit_height : ∀ i ω, X i ω ≡ Q i * (W i ω / Q i) + X i ω % Q i [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  have l₃ : ∀ α i, Loc (![fun i ω => Q i * (W i ω / Q i) + X i ω % Q i, Y₂] α i) := fun α => by
    fin_cases α
    exacts [c₁.1 0, h_loc_14213]
  refine ⟨_, c₁, c₂.residue_condition_of_compatible l₃ (residue_families_compatible_of_pointwise c₂.1 l₃ fun α => ?_), ?_, ?_⟩
  · fin_cases α
    · refine is_big_o_of_nonneg_of_eventually_le hX (fun _ => measureReal_nonneg)
        (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ?_)
      exact congrArg (Q i * (W i ω / Q i) + ·) hc.symm
    · exact residue_family_compatible.exists_root_reflection_matrix _
  · simp only [SubmodulePreorder, orbit_height, not_true, Set.ofPred_false, measureReal_empty]
    exact isBigO_zero _ _
  · exact is_big_o_of_nonneg_of_eventually_le hX (fun _ => measureReal_nonneg)
      (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ((orbit_height i ω).symm.trans hc))

section prime_power_residue_condition_1
variable [DecidableEq σ] [DecidableEq τ]
theorem exists_prime_power_coordinate_pair {Z : σ → prime_residue_family} (l : ∀ α i, Loc (Z α i)) (h : R.prime_residue_family_condition Z) : ∃ E, R.prime_power_residue_family_condition Z E := by
  choose E hE hle_121 using fun p : ℕ × Nat.Primes =>
    modular_reduction_distribution (q := (p.2 : ℕ) ^ R.n) (Z := fun α => Z α p.1) fun α => l α p.1
  exact ⟨E, Eventually.of_forall hE,
    is_big_o_of_nonneg_of_eventually_le (prime_scale_error_big_o.1 h) (fun _ => frame_weight_nonneg _) (Eventually.of_forall hle_121)⟩
theorem prime_power_residue_family_condition.residue_family_of_prime_power {Z : σ → prime_residue_family} {E} (h : R.prime_power_residue_family_condition Z E) (l : ∀ α i, Loc (Z α i)) : R.prime_residue_family_condition Z :=
  prime_scale_error_big_o.2 (is_big_o_of_nonneg_of_eventually_le h.2 (fun _ => measure_weight_nonneg_1 _ _) (h.1.mono fun p hp => measure_disagreement_le (fun α => l α p.1) hp))
theorem prime_power_residue_family_condition.comp {Z : σ → prime_residue_family} {E} (h : R.prime_power_residue_family_condition Z E) (e : τ ↪ σ) : R.prime_power_residue_family_condition (Z ∘ e) fun p => E p ∘ e :=
  prime_scale_of_eventually_surjective h (fun _ => AddMonoidHom.pi fun β => Pi.evalAddMonoidHom _ (e β))
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl
theorem prime_power_residue_family_condition.smul {Z : σ → prime_residue_family} {E} (h : R.prime_power_residue_family_condition Z E) (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarieties_1) :
    R.prime_power_residue_family_condition (fun α => g • Z α) fun p α => prime_power_lift_condition_reindex (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.prime_power_lift_condition_reindex (g p.1), is_big_o_of_nonneg_of_eventually_le h.2 (fun _ => frame_weight_nonneg _) (h.1.mono fun p hp => ?_)⟩
  exact (PrimeLocalAnalysis.frame_matrix_reindex_eq (g p.1) ((hp.1.exi_114 (PrimeLocalAnalysis.Loc.wei_100 fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).le
theorem prime_power_residue_family_condition.residue_condition_congr {Z Z' : σ → prime_residue_family} {E} (h : R.prime_power_residue_family_condition Z E) (e : ∀ α, R.residue_family_compatible (Z α) (Z' α)) : R.prime_power_residue_family_condition Z' E := by
  refine ⟨h.1, is_big_o_of_nonneg_of_eventually_le (h.2.add (IsBigO.sum (s := Finset.univ) fun α _ => IsBigO.comp_tendsto (e α) R.tendsto_fst_ultrafilter))
    (fun _ => frame_weight_nonneg _) (Eventually.of_forall fun p => ?_)⟩
  have hsub : {ω | ∃ α, E p α ω ≠ (Z' α p.1 ω : ZMod _)} ⊆
      {ω | ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)} ∪ ⋃ α, {ω | Z α p.1 ω ≠ Z' α p.1 ω} := by
    rintro ω ⟨α, hα⟩
    by_cases int_109 : Z α p.1 ω = Z' α p.1 ω
    · exact Or.inl ⟨α, by rwa [int_109]⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨α, int_109⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measureReal_iUnion_fintype_le _).trans_eq (by rw [Finset.sum_apply]; rfl)
theorem prime_power_residue_family_condition.finite_polynomial_system_estimate {Z : σ → prime_residue_family} {E} (h : R.prime_power_residue_family_condition Z E) {α γ : σ} (eva_108 : α ≠ γ) {β χ : prime_measure_index_1} (hβ : R.finite_family_count_condition β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) : R.prime_power_residue_family_condition (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have := prime_scale_of_eventually_surjective h (Z' := Function.update Z α (β • Z α + χ • Z γ))
    (fun p => weighted_univariate_substitution α γ (β p.1 : ZMod _) (χ p.1 : ZMod _))
    ((eventually_is_unit_prime_power hβ h0).mono fun p hp => weighted_substitution_surjective eva_108 hp _) fun p ω => by
      funext δ
      by_cases hδ : δ = α <;> simp [weighted_univariate_substitution, hδ]
  convert this using 1
  funext p δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [weighted_univariate_substitution]
  · simp [weighted_univariate_substitution, hδ]
end prime_power_residue_condition_1

theorem prime_residue_bounds.residue_family_of_bounds {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ} (h : R.prime_residue_bounds Z z) : R.prime_residue_family_condition Z := by
  have hn := (h.2.2.add (admissible_error_const_div (Fintype.card σ * 2))).comp_tendsto R.tendsto_fst_ultrafilter
  refine prime_scale_error_big_o.2 (is_big_o_of_nonneg_of_eventually_le hn (fun _ => measure_weight_nonneg_1 _ _) ?_)
  filter_upwards [eventually_prime_scale_bound, R.tendsto_fst_ultrafilter.eventually (eventually_all.2 fun α => (h.2.1 α).1),
    R.tendsto_fst_ultrafilter.eventually eventually_index_pos] with p hp hz blo_104
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine (product_measure_le_weighted_bound (fun α => h.1 α p.1) _ (fun _ => by exact_mod_cast h1) _).trans
    (add_le_add le_rfl ((weighted_valuation_le_sum _ _ fun _ => h1).trans ?_))
  rw [mul_div_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => (residue_measure_error_le _ h1).trans ?_
  rw [div_le_div_iff₀ (Real.exp_pos _) blo_104]
  linarith [Real.exp_le_exp.2 (hz α)]
theorem prime_residue_family_condition.comp {Z : σ → prime_residue_family} (h : R.prime_residue_family_condition Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.prime_residue_family_condition (Z ∘ e) := by
  classical
  obtain ⟨E, hE⟩ := exists_prime_power_coordinate_pair l h
  exact (hE.comp e).residue_family_of_prime_power fun β => l (e β)
theorem prime_residue_family_condition.residue_condition_of_compatible {Z Z' : σ → prime_residue_family} (h : R.prime_residue_family_condition Z) (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.residue_families_compatible Z Z') : R.prime_residue_family_condition Z' := by
  refine prime_scale_error_big_o.2 (is_big_o_of_nonneg_of_eventually_le ((IsBigO.comp_tendsto hl.symm R.tendsto_fst_ultrafilter).add (prime_scale_error_big_o.1 h))
    (fun _ => measure_weight_nonneg_1 _ _) (Eventually.of_forall fun p => ?_))
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have := product_measure_le_weighted_bound (fun α => l' α p.1) (fun _ => (((p.2 : ℕ) ^ R.n : ℕ) : ℤ)) (fun _ => by exact_mod_cast h1)
    (IntegralFieldRealization.map fun ω α => Z α p.1 ω)
  rwa [realization_map_comp (PrimeLocalAnalysis.Loc.wei_100 fun α => l α p.1)] at this
theorem prime_residue_family_condition.finite_polynomial_system_estimate [DecidableEq σ] {Z : σ → prime_residue_family} (h : R.prime_residue_family_condition Z) (l : ∀ α i, Loc (Z α i)) {α γ : σ}
    (eva_108 : α ≠ γ) {β χ : prime_measure_index_1} (hβ : R.finite_family_count_condition β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.prime_residue_family_condition (Function.update Z α (β • Z α + χ • Z γ)) := by
  obtain ⟨E, hE⟩ := exists_prime_power_coordinate_pair l h
  refine (hE.finite_polynomial_system_estimate eva_108 hβ h0).residue_family_of_prime_power fun δ i => ?_
  by_cases hδ : δ = α
  · rw [hδ, Function.update_self]
    exact ((l α i).exi_114 (l γ i)).comp fun c => β i * c.1 + χ i * c.2
  · rw [Function.update_of_ne hδ]
    exact l δ i
end UltrafilterScale

end Ari_102.number_field_zeta_condition
