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
theorem filtered_model_lift_of_exp_bound {Z : prime_residue_family} {z} {V : τ → prime_residue_family} (h : R.locus_weight_bound Z z)
    (l : ∀ β i, Loc (V β i)) (hi : R.joint_vs_product_residue_error Z V) (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.rooted_direction_relation (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.locus_weight_bound (fun i ω => Z i ω + f i fun β => V β i ω) z ∧
      R.joint_vs_product_residue_error (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨l₀, hz, -⟩ := approx_uniform_iff.1 h
  have h_loc_5738 : ∀ i, Loc fun ω β => V β i ω := fun i => PrimeLocalAnalysis.Loc.wei_100 fun β => l β i
  refine PairedFrameCondition.locus_and_residue_of_valuation (is_big_o_of_nonneg_of_eventually_le (admissible_error_sequence.add (paired_frame_of_residue_condition h hi)
    (admissible_error_sequence.add (admissible_error_const_div (2 * |C|)) hC)) (fun _ => measure_weight_nonneg_1 _ _) ?_)
    (fun i => ((l₀ i).exi_114 (h_loc_5738 i)).comp fun c => c.1 + f i c.2) l hz
  filter_upwards [eventually_index_pos] with i blo_104
  refine (valuation_weight_le_joint (l₀ i) (h_loc_5738 i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans_eq ?_
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos blo_104]
  congr 2
  field_simp

theorem filtered_model_exponential_bound [DecidableEq σ] {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ} (h : R.prime_residue_bounds Z z)
    (α : σ) (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.rooted_direction_relation (fun i ω => f i fun β => Z β i ω)
      fun i => C * Real.exp (z α i) / R.J i) :
    R.prime_residue_bounds (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.residue_families_compatible Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
  have hf' : ∀ i (x : σ → ℤ), (f i fun β => if β = α then 0 else x β) = f i x :=
    fun i x => hf i fun β hβ => by simp_all
  obtain ⟨hs, hn⟩ := filtered_model_lift_of_exp_bound (V := Z ∘ e) (h.specialization_add_smul α) (fun β => h.1 (e β))
    (h.residue_condition_of_avoiding_index α e fun β => β.2) (fun i x => f i fun β => if hβ : β = α then 0 else x ⟨β, hβ⟩)
    (by simpa [e, hf'] using hb)
  have hc : R.prime_residue_bounds (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert ((h.comp e).option hs hn).comp ⟨fun β => if hβ : β = α then none else some ⟨β, hβ⟩,
      fun β γ => by by_cases hβ : β = α <;> by_cases hγ : γ = α <;> simp_all⟩ using 1 <;>
      funext β <;> by_cases hβ : β = α <;> subst_vars <;> simp [*, e]
  exact ⟨hc, h.residue_compatible_of_uniformization hc⟩

theorem residue_family_growth_estimate {Z₁ Z₀ : prime_residue_family} {z} {V : τ → prime_residue_family} (l₁ : ∀ i, Loc (Z₁ i))
    (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i)) (hz : R.max_valuation_eq_pow_mul_max_valuation z) (u : ℕ → ℕ)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((exists_threshold_for_log_bound (z i - Real.log (u i))).prod
        (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod (IntegralFieldRealization.map fun ω β => V β i ω))) :
    R.locus_weight_bound (algebraic_relation_of_cofinite_specializations u • Z₁ + Z₀) z ∧ R.joint_vs_product_residue_error (algebraic_relation_of_cofinite_specializations u • Z₁ + Z₀) V := by
  have l₂ : ∀ i, Loc fun ω => (Z₁ i ω, Z₀ i ω) := fun i => (l₁ i).exi_114 (l₀ i)
  refine PairedFrameCondition.locus_and_residue_of_valuation (is_big_o_of_nonneg_of_eventually_le (admissible_error_sequence.add h (admissible_error_of_exp_bound (hu.mono fun i hi => hi.2)))
    (fun _ => measure_weight_nonneg_1 _ _) ?_) (fun i => (l₂ i).comp fun c => (u i : ℤ) * c.1 + c.2) l hz
  filter_upwards [hu] with i hi
  have := probability_integer_pair_measure (z i) hi.1
  exact (local_probability_bound (l₂ i) (PrimeLocalAnalysis.Loc.wei_100 fun β => l β i) (integer_pair_measure (z i) (u i)) (exists_threshold_for_log_bound (z i))
    fun c => (u i : ℤ) * c.1 + c.2).trans (add_le_add le_rfl (mapped_measure_error_le (z i) hi.1))

theorem prime_residue_bounds.bounded_doubled_coordinates {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) : R.PeriodIsogenyData Z fun α => R.hom_100 (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.admissible_error_sequence fun i =>
      valuation_bound_weighted_family ((exists_threshold_for_log_bound (z α i)).map fun x => x % (Q α i : ℤ)) (integer_measure (Q α i)) := fun α => by
    rcases hQ α with e | e
    · exact admissible_error_zero.congr' (Eventually.of_forall fun i => by
      simp only [e, Pi.one_apply, Nat.cast_one, map_mod_one, weighted_family_self])
    · exact (admissible_error_of_exp_bound (eventually_mul_le_exp (h.2.1 α) (h1 α) (hE α) e)).mono
        (fun _ => measure_weight_nonneg_1 _ _) fun i => residue_measure_error_le _ (h1 α i)
  exact (h.2.2.add (admissible_error_sequence.pol_100 hα)).mono (fun _ => measure_weight_nonneg_1 _ _) fun i =>
    (product_measure_le_weighted_bound (h.1 · i) _ (fun α => by exact_mod_cast h1 α i) _).trans
      (add_le_add le_rfl (weighted_valuation_le_sum _ _ (h1 · i)))

theorem PeriodIsogenyData.comp {Z : σ → prime_residue_family} {t} (h : R.PeriodIsogenyData Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.PeriodIsogenyData (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  have ext : ∀ P : σ → (ℕ → ℕ) → Prop, (∀ b, P (e b) (Q b)) → (∀ α, P α 1) →
      ∀ α, P α (Function.extend e Q 1 α) := fun P hb h1 α => by
    classical
    rw [Function.extend_def]
    split_ifs with h
    · have := hb h.choose
      rwa [h.choose_spec] at this
    exact h1 α
  have h_loc_21736 := ext (fun _ q => ∀ i, 1 ≤ q i) h1 fun _ _ => le_rfl
  refine (h _ h_loc_21736 (ext (fun _ q => R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations q)) hE fun _ => R.finite_family_count_const 1)
    (ext (fun α q => q = 1 ∨ R.hom_100 (fun i => Real.log (q i)) < t α) hQ fun _ => Or.inl rfl)).mono
    (fun _ => measure_weight_nonneg_1 _ _) fun i => ?_
  have := fun α => is_probability_measure_of_one_le (u := Function.extend e Q 1 α i) (by exact_mod_cast h_loc_21736 α i)
  have h' := valuation_bound_of_probability
    (PrimeLocalAnalysis.Loc.wei_100 fun α => (l α i).comp (· % (Function.extend e Q 1 α i : ℤ)))
    (fun x b => x (e b)) (Measure.pi fun α => integer_measure (Function.extend e Q 1 α i))
  rw [map_pi_embedding] at h'
  simpa only [e.injective.extend_apply, Function.comp_apply] using h'

private theorem independent_product_tail_bound {X Y W : prime_residue_family} {x y} (h : R.prime_residue_bounds ![X, Y] ![x, y]) (hW : R.locus_weight_bound W x)
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i))
    (hi : ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (X i ω, fun _ : Unit => Y i ω)) IntegralFieldRealization) :
    R.prime_residue_bounds ![algebraic_relation_of_cofinite_specializations Q • (fun i ω => W i ω / (Q i : ℤ)) + fun i ω => X i ω % (Q i : ℤ), Y]
      ![x, y] := by
  have hj : PairedFrameCondition R X x fun _ : Unit => Y :=
    paired_frame_of_residue_condition (h.specialization_add_smul 0) (h.residue_condition_of_avoiding_index 0 (fun _ => 1) (by decide))
  have hd := admissible_error_of_exp_bound (hQ.mono fun _ h => h.2)
  obtain ⟨h₁, h₂⟩ := residue_family_growth_estimate (fun i => (hW.1 () i).comp (· / (Q i : ℤ)))
    (fun i => (h.1 0 i).comp (· % (Q i : ℤ))) (fun _ => h.1 1) (hW.2.1 ()) Q hQ
    (is_big_o_of_nonneg_of_eventually_le ((hW.weighted_family_map_1.add hd).add (admissible_error_sequence.add hj hd)) (fun _ => measure_weight_nonneg_1 _ _)
      (hQ.mono fun i hq =>
        quotient_remainder_weight_bound (hW.1 () i) (h.1 0 i) (PrimeLocalAnalysis.Loc.wei_100 fun _ => h.1 1 i) (x i) hq.1 (hi i)))
  exact prime_residue_bounds_pair_1 h₁ (h.specialization_add_smul 1) h₂

theorem exists_residue_bound_extension {X Y X₂ Y₂ : prime_residue_family} {x y} (h : R.prime_residue_bounds ![X, Y] ![x, y])
    (h₂ : R.prime_residue_bounds ![X₂, Y₂] ![x, y]) (Q : ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.SubmodulePreorder Q X X₂) :
    ∃ X₃, R.prime_residue_bounds ![X₃, Y] ![x, y] ∧ R.prime_residue_bounds ![X₃, Y₂] ![x, y] ∧ R.SubmodulePreorder Q X X₃ ∧
      R.SubmodulePreorder Q X₃ X₂ := by
  obtain ⟨W, hW, hi⟩ := scaled_box_comparison (Z := Sum.elim ![X, Y] ![X₂, Y₂])
    (fun | .inl a => h.1 a | .inr a => h₂.1 a) (h.2.1 0)
  have c₁ := independent_product_tail_bound h hW Q hQ fun i => (hi i).comp (φ := id)
    (ψ := fun v : Fin 2 ⊕ Fin 2 → ℤ => (v (.inl 0), fun _ : Unit => v (.inl 1)))
    measurable_id Measurable.of_discrete
  have c₂ := independent_product_tail_bound h₂ hW Q hQ fun i => (hi i).comp (φ := id)
    (ψ := fun v : Fin 2 ⊕ Fin 2 → ℤ => (v (.inr 0), fun _ : Unit => v (.inr 1)))
    measurable_id Measurable.of_discrete
  have e : ∀ i ω, X i ω ≡ (algebraic_relation_of_cofinite_specializations Q • (fun i ω => W i ω / (Q i : ℤ)) + fun i ω => X i ω % (Q i : ℤ))
      i ω [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  refine ⟨_, c₁, c₂.residue_condition_of_compatible ?l (residue_families_compatible_of_pointwise c₂.1 ?l fun α => ?_),
    admissible_error_sequence.mono hX (fun _ => measureReal_nonneg) fun i =>
      measureReal_mono fun ω hω => (hω (e i ω)).elim,
    admissible_error_sequence.mono hX (fun _ => measureReal_nonneg) fun i =>
      measureReal_mono fun ω hω h' => hω ((e i ω).symm.trans h')⟩
  · intro α; fin_cases α; exacts [c₁.1 0, h₂.1 1]
  fin_cases α
  exacts [admissible_error_sequence.mono hX (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω h' => hω (by simp [h'.eq]), residue_family_compatible.exists_root_reflection_matrix _]

section prime_power_residue_condition_1
variable [DecidableEq σ] [DecidableEq τ]
theorem exists_prime_power_coordinate_pair {Z : σ → prime_residue_family} (l : ∀ α i, Loc (Z α i)) (h : R.prime_residue_family_condition Z) :
    ∃ E, R.prime_power_residue_family_condition Z E := by
  choose E hE using fun p : ℕ × Nat.Primes =>
    modular_reduction_distribution (q := (p.2 : ℕ) ^ R.n) fun α => l α p.1
  exact ⟨E, Eventually.of_forall fun p => (hE p).1, is_big_o_of_nonneg_of_eventually_le (prime_scale_error_big_o.1 h)
    (fun _ => frame_weight_nonneg _) (Eventually.of_forall fun p => (hE p).2)⟩

theorem prime_power_residue_family_condition.residue_family_of_prime_power {Z : σ → prime_residue_family} {E} (h : R.prime_power_residue_family_condition Z E) (l : ∀ α i, Loc (Z α i)) :
    R.prime_residue_family_condition Z :=
  prime_scale_error_big_o.2 (is_big_o_of_nonneg_of_eventually_le h.2 (fun _ => measure_weight_nonneg_1 _ _)
    (h.1.mono fun p hp => measure_disagreement_le (fun α => l α p.1) hp))

theorem prime_power_residue_family_condition.comp {Z : σ → prime_residue_family} {E} (h : R.prime_power_residue_family_condition Z E) (e : τ ↪ σ) :
    R.prime_power_residue_family_condition (Z ∘ e) fun p => E p ∘ e :=
  prime_scale_of_eventually_surjective h (fun _ => AddMonoidHom.mk' (· ∘ e) fun _ _ => rfl)
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl

theorem prime_power_residue_family_condition.smul {Z : σ → prime_residue_family} {E} (h : R.prime_power_residue_family_condition Z E) (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarieties_1) :
    R.prime_power_residue_family_condition (fun α => g • Z α) fun p α => prime_power_lift_condition_reindex (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.prime_power_lift_condition_reindex (g p.1), h.2.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [h.1] with p hp
  exact (PrimeLocalAnalysis.frame_matrix_reindex_eq (g p.1) ((hp.1.exi_114 (PrimeLocalAnalysis.Loc.wei_100 fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).symm

theorem prime_power_residue_family_condition.residue_condition_congr {Z Z' : σ → prime_residue_family} {E} (h : R.prime_power_residue_family_condition Z E) (e : ∀ α, R.residue_family_compatible (Z α) (Z' α)) :
    R.prime_power_residue_family_condition Z' E := by
  refine ⟨h.1, is_big_o_of_nonneg_of_eventually_le (h.2.add ((admissible_error_sequence.pol_100 e).comp_tendsto R.tendsto_fst_ultrafilter)) (fun _ => frame_weight_nonneg _)
    (Eventually.of_forall fun p => le_trans ?_ ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_iUnion_fintype_le _))))⟩
  refine measureReal_mono fun ω ⟨α, hα⟩ => ?_
  by_cases hz : Z α p.1 ω = Z' α p.1 ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨α, hz⟩)

theorem prime_power_residue_family_condition.finite_polynomial_system_estimate {Z : σ → prime_residue_family} {E} (h : R.prime_power_residue_family_condition Z E) {α γ : σ} (eva_108 : α ≠ γ) {β χ : prime_measure_index_1}
    (hβ : R.finite_family_count_condition β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.prime_power_residue_family_condition (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have e := prime_scale_of_eventually_surjective (Z' := Function.update Z α (β • Z α + χ • Z γ)) h
    (fun p => weighted_univariate_substitution α γ (β p.1 : ZMod ((p.2 : ℕ) ^ R.n)) (χ p.1))
    ((eventually_is_unit_prime_power hβ h0).mono fun p hp => weighted_substitution_surjective eva_108 hp _) fun p ω => by
      funext δ; by_cases hδ : δ = α <;> simp [weighted_univariate_substitution, hδ]
  convert e using 2 with p
  funext δ ω
  by_cases hδ : δ = α <;> simp [weighted_univariate_substitution, hδ]

end prime_power_residue_condition_1

theorem prime_residue_bounds.residue_family_of_bounds {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ} (h : R.prime_residue_bounds Z z) : R.prime_residue_family_condition Z := by
  refine prime_scale_error_big_o.2 (is_big_o_of_nonneg_of_eventually_le ((h.2.2.add (admissible_error_sequence.pol_100 fun (_ : σ) => admissible_error_const_div 2)).comp_tendsto
    R.tendsto_fst_ultrafilter) (fun _ => measure_weight_nonneg_1 _ _) ?_)
  filter_upwards [eventually_prime_scale_bound, R.tendsto_fst_ultrafilter.eventually eventually_index_pos,
    eventually_all.2 fun α => R.tendsto_fst_ultrafilter.eventually (h.2.1 α).1] with p hq blo_104 hz
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_pow _ _ p.2.2.pos
  refine (product_measure_le_weighted_bound (h.1 · p.1) _ (fun _ => by exact_mod_cast h1) _).trans (add_le_add le_rfl
    ((weighted_valuation_le_sum (z · p.1) _ fun _ => h1).trans (Finset.sum_le_sum fun α _ =>
      (residue_measure_error_le _ h1).trans ((div_le_div_iff₀ (Real.exp_pos _) blo_104).2 ?_))))
  nlinarith [hq.trans (Real.exp_le_exp.2 (hz α))]

theorem prime_residue_family_condition.comp {Z : σ → prime_residue_family} (h : R.prime_residue_family_condition Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.prime_residue_family_condition (Z ∘ e) := by
  refine is_big_o_of_nonneg_of_eventually_le h (fun _ => measure_weight_nonneg_1 _ _) ?_
  filter_upwards [eventually_prime_snd] with p hp
  have := is_probability_measure_of_one_le (u := (p.2 : ℤ) ^ R.n) (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))
  have h' := valuation_bound_of_probability (PrimeLocalAnalysis.Loc.wei_100 fun α => (l α p.1).comp (· % (p.2 : ℤ) ^ R.n))
    (fun x b => x (e b)) (Measure.pi fun _ => integer_measure ((p.2 : ℤ) ^ R.n))
  rwa [map_pi_embedding] at h'

theorem prime_residue_family_condition.residue_condition_of_compatible {Z Z' : σ → prime_residue_family} (h : R.prime_residue_family_condition Z) (l : ∀ α i, Loc (Z α i))
    (l' : ∀ α i, Loc (Z' α i)) (hl : R.residue_families_compatible Z Z') : R.prime_residue_family_condition Z' := by
  refine is_big_o_of_nonneg_of_eventually_le ((IsBigO.comp_tendsto hl.symm R.first_projection_converges).add h) (fun _ => measure_weight_nonneg_1 _ _) ?_
  filter_upwards [eventually_prime_snd] with p hp
  have := is_probability_measure_of_one_le (u := (p.2 : ℤ) ^ R.n) (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))
  have h' := valuation_bound_of_probability (PrimeLocalAnalysis.Loc.wei_100 (l' · p.1)) (fun x α => x α % (p.2 : ℤ) ^ R.n)
    (IntegralFieldRealization.map fun ω α => Z α p.1 ω)
  rw [realization_map_comp (PrimeLocalAnalysis.Loc.wei_100 (l · p.1))] at h'
  exact (valuation_bound_triangle _ _ _).trans (add_le_add h' le_rfl)

theorem prime_residue_family_condition.finite_polynomial_system_estimate [DecidableEq σ] {Z : σ → prime_residue_family} (h : R.prime_residue_family_condition Z) (l : ∀ α i, Loc (Z α i))
    {α γ : σ} (eva_108 : α ≠ γ) {β χ : prime_measure_index_1} (hβ : R.finite_family_count_condition β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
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
