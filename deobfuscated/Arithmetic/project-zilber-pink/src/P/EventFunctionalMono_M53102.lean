module
public import P.ExistsUniformApproximationExponent_M63189

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace Ari_102.FiniteIntegration
open complex_function_condition_2

variable {Ω Ω' α β ι : Type*} [Fintype Ω] [Fintype Ω']

theorem field_realization_eq_coordinates (p : Ω → Prop) [DecidablePred p] : thi_100 p = #(univ.filter p) / Fintype.card Ω := by
  unfold thi_100; congr

theorem frame_matrix_congr {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : thi_100 p = thi_100 q :=
  congrArg thi_100 (funext fun ω => propext (h ω))

theorem event_functional_mono {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : thi_100 p ≤ thi_100 q := by
  classical
  simp only [field_realization_eq_coordinates]; gcongr; exact h _

theorem finite_union_le_sum (s : Finset ι) (p : ι → Ω → Prop) :
    thi_100 (fun ω => ∃ i ∈ s, p i ω) ≤ ∑ i ∈ s, thi_100 (p i) := by
  classical
  simp only [field_realization_eq_coordinates, ← sum_div, ← Nat.cast_sum]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ((card_le_card fun ω hω => ?_).trans card_biUnion_le))
    (Nat.cast_nonneg _)
  simpa [mem_biUnion] using hω

theorem invariant_under_equiv (e : Ω ≃ Ω') (p : Ω' → Prop) : thi_100 (fun ω => p (e ω)) = thi_100 p := by
  classical
  simp only [field_realization_eq_coordinates, ← Fintype.card_subtype]
  rw [Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl), Fintype.card_congr e]

theorem event_weight_eq_sum_fibers [Fintype β] (A : Ω → β) (p : β → Prop) [DecidablePred p] :
    thi_100 (fun ω => p (A ω)) = ∑ b with p b, thi_100 fun ω => A ω = b := by
  classical
  simp only [field_realization_eq_coordinates, ← sum_div, ← Nat.cast_sum]
  rw [card_eq_sum_card_fiberwise (f := A) (t := univ.filter p) fun ω hω => by simpa using hω]
  congr 2
  refine sum_congr rfl fun b hb => congrArg card ?_
  ext ω
  simp only [mem_filter, mem_univ, true_and] at hb ⊢
  exact ⟨And.right, fun h => ⟨h ▸ hb, h⟩⟩

theorem uniform_probability_singleton (h_loc_16306 : Ω) : thi_100 (fun ω => ω = h_loc_16306) = 1 / Fintype.card Ω := by
  classical
  rw [field_realization_eq_coordinates, card_eq_one.2 ⟨h_loc_16306, by ext; simp⟩, Nat.cast_one]

theorem uniform_probability_equiv {G G' : Type*} [AddGroup G] [AddGroup G'] [Fintype G] [Fintype G'] (f : G →+ G')
    (hf : Function.Surjective f) (p : G' → Prop) : thi_100 (fun a => p (f a)) = thi_100 p := by
  classical
  have hc : ∀ b, thi_100 (fun a => f a = b) = thi_100 (fun a => f a = 0) := fun b => by
    obtain ⟨a₀, rfl⟩ := hf b
    exact (invariant_under_equiv (Equiv.addRight a₀) _).symm.trans (frame_matrix_congr fun a => by simp)
  have h1 : (Fintype.card G' : ℝ) * thi_100 (fun a => f a = 0) = 1 := by
    have h := event_weight_eq_sum_fibers f (fun _ => True)
    rw [field_realization_eq_coordinates, filter_true_of_mem fun _ _ => trivial, card_univ, div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      filter_true_of_mem fun _ _ => trivial, sum_congr rfl fun b _ => hc b, sum_const, card_univ, nsmul_eq_mul] at h
    exact h.symm
  rw [event_weight_eq_sum_fibers f p, sum_congr rfl fun b _ => hc b, sum_const, nsmul_eq_mul, field_realization_eq_coordinates p,
    eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_assoc, mul_comm (thi_100 _), h1, mul_one]

theorem uniform_probability_forall [Fintype ι] [DecidableEq ι] [Fintype α] (p : ι → α → Prop) :
    thi_100 (fun a : ι → α => ∀ i, p i (a i)) = ∏ i, thi_100 (p i) := by
  classical
  rw [field_realization_eq_coordinates, show (univ.filter fun a : ι → α => ∀ i, p i (a i)) = Fintype.piFinset fun i => univ.filter (p i) by
    ext; simp]
  simp [field_realization_eq_coordinates, prod_div_distrib]

theorem entropy_eq_sum_neg_mul_log_1 (Y : Ω → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    H Y = ∑ a ∈ s, Real.negMulLog (thi_100 fun ω => Y ω = a) := by
  classical
  rw [H]
  refine sum_subset (fun a ha => ?_) fun a _ ha => ?_
  · obtain ⟨ω, -, rfl⟩ := mem_image.1 ha; exact hs ω
  · rw [field_realization_eq_coordinates, filter_false_of_mem fun ω _ (h : Y ω = a) => ha (h ▸ mem_image_of_mem Y (mem_univ ω))]
    simp

theorem tendsto_prime_local_height [Fintype β] {Θ : ℕ → Type*} [∀ k, Fintype (Θ k)] (A : ∀ k, Θ k → β)
    (h : ∀ b, Tendsto (fun k => thi_100 fun ω => A k ω = b) atTop (𝓝 (1 / Fintype.card β))) (φ : β → α) :
    Tendsto (fun k => H fun ω => φ (A k ω)) atTop (𝓝 (H φ)) := by
  classical
  have hs : ∀ b, φ b ∈ univ.image φ := fun b => mem_image_of_mem φ (mem_univ b)
  rw [funext fun k => entropy_eq_sum_neg_mul_log_1 (fun ω => φ (A k ω)) _ fun ω => hs _, entropy_eq_sum_neg_mul_log_1 φ _ hs]
  refine tendsto_finsetSum _ fun a _ => (Real.continuous_negMulLog.tendsto _).comp ?_
  have hk : ∀ k, (thi_100 fun ω => φ (A k ω) = a) = ∑ b with φ b = a, thi_100 fun ω => A k ω = b :=
    fun k => event_weight_eq_sum_fibers (A k) fun b => φ b = a
  rw [funext hk, show (thi_100 fun b => φ b = a) = ∑ b with φ b = a, thi_100 fun b' : β => b' = b from
    event_weight_eq_sum_fibers id fun b => φ b = a]
  exact tendsto_finsetSum _ fun b _ => by rw [uniform_probability_singleton]; exact h b

theorem probability_difference_le_disagreement [Fintype β] (f f' : Ω → β) : ∃ e : Equiv.Perm Ω,
    thi_100 (fun ω => f' (e ω) ≠ f ω) ≤ ∑ b, |thi_100 (fun ω => f ω = b) - thi_100 fun ω => f' ω = b| := by
  classical
  set c : (Ω → β) → β → ℕ := fun g b => #(univ.filter fun ω => g ω = b) with hc
  set m : β → ℕ := fun b => min (c f b) (c f' b) with hm
  have hψ : ∀ g : Ω → β, (∀ b, m b ≤ c g b) →
      ∃ u : (Σ b, Fin (m b)) → Ω, Function.Injective u ∧ ∀ p, g (u p) = p.1 := by
    intro g hg
    have ψ := fun b => (Function.Embedding.nonempty_of_card_le (α := Fin (m b)) (β := {ω // g ω = b})
      (by simpa [Fintype.card_subtype] using hg b)).some
    refine ⟨fun p => (ψ p.1 p.2).1, ?_, fun p => (ψ p.1 p.2).2⟩
    rintro ⟨b, i⟩ ⟨b', i'⟩ h_ne_zero_1195
    have h_ne_zero_1195 : ((ψ b i) : Ω) = ψ b' i' := h_ne_zero_1195
    obtain rfl : b = b' := (ψ b i).2.symm.trans (by rw [h_ne_zero_1195]; exact (ψ b' i').2)
    exact congrArg (Sigma.mk b) ((ψ b).injective (Subtype.ext h_ne_zero_1195))
  obtain ⟨u, hu, hfu⟩ := hψ f fun b => min_le_left _ _
  obtain ⟨u', hu', h_loc_1687⟩ := hψ f' fun b => min_le_right _ _
  obtain ⟨g, hg⟩ := (show (Set.range u).MapsTo (Function.extend u u' id) ↑(univ : Finset Ω) from
    fun _ _ => mem_coe.2 (mem_univ _)).exists_equiv_extend_of_card_eq card_univ.symm (by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
      rw [hu.extend_apply, hu.extend_apply] at h
      rw [hu' h])
  refine ⟨g.trans (Equiv.subtypeUnivEquiv mem_univ), ?_⟩
  have he : ∀ p, f' (g (u p)) = f (u p) := fun p => by rw [hg _ ⟨p, rfl⟩, hu.extend_apply, h_loc_1687, hfu]
  have hM : (#(univ.filter fun ω => f' (g ω) ≠ f ω) : ℝ) + ∑ b, (m b : ℝ) ≤ Fintype.card Ω := by
    have hR : #(univ.image u) = ∑ b, m b := by
      rw [card_image_of_injective _ hu, card_univ, Fintype.card_sigma]; simp
    rw [← Nat.cast_sum, ← hR, ← Nat.cast_add, Nat.cast_le, ← card_union_of_disjoint]
    · exact card_le_univ _
    · rw [disjoint_left]; rintro ω hω hR
      obtain ⟨p, -, rfl⟩ := mem_image.1 hR; exact (mem_filter.1 hω).2 (he p)
  have hN : (Fintype.card Ω : ℝ) = ∑ b, (c f b : ℝ) := by
    rw [← Nat.cast_sum, ← card_univ, card_eq_sum_card_fiberwise fun _ _ => mem_univ (f _)]
  have h_loc_5629 := sum_le_sum fun b (_ : b ∈ univ) =>
    show (c f b : ℝ) - m b ≤ |(c f b : ℝ) - c f' b| by
      rw [hm, Nat.cast_min]; rcases le_total (c f b : ℝ) (c f' b) with h | h <;> simp [h, le_abs_self]
  rw [sum_sub_distrib] at h_loc_5629
  simp only [field_realization_eq_coordinates, ← sub_div, abs_div, Nat.abs_cast, ← sum_div]
  exact div_le_div_of_nonneg_right (by simpa using (by linarith : _ ≤ ∑ b, |(c f b : ℝ) - c f' b|))
    (Nat.cast_nonneg _)

theorem joint_statistic_small_of_rare_disagreement (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Ω α : Type} [Fintype Ω] (Y Z : Ω → α) (s : Finset α), #s ≤ n → (∀ ω, Y ω ∈ s) →
      thi_100 (fun ω => Y ω ≠ Z ω) ≤ δ → joint_statistic Y Z ≤ ε := by
  have hc : ContinuousAt (fun x : ℝ => Real.binEntropy x + x * Real.log n) 0 :=
    (Real.binEntropy_continuous.add (continuous_id.mul continuous_const)).continuousAt
  obtain ⟨η, hη, complex_coordinates⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨η / 2, half_pos hη, fun {Ω α} _ Y Z s hs hY hpr => ?_⟩
  have hq := frame_weight_nonneg fun ω => Y ω ≠ Z ω
  have hf := complex_coordinates (x := thi_100 fun ω => Y ω ≠ Z ω) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hq]; linarith)
  simp only [Real.binEntropy_zero, zero_mul, add_zero, Real.dist_eq, sub_zero] at hf
  have exh_100 : Real.log #s ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos #s with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg n
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 hs)
  have h := conditional_entropy_error_bound Y Z id s hY
  simp only [id] at h
  nlinarith [le_abs_self (Real.binEntropy (thi_100 fun ω => Y ω ≠ Z ω) + (thi_100 fun ω => Y ω ≠ Z ω) * Real.log n),
    mul_le_mul_of_nonneg_left exh_100 hq]

end Ari_102.FiniteIntegration
