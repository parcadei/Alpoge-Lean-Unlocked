module
public import P.IsScalarMatrix_M39924
import P.LargePrimeFrameEstimate_M56068
import P.FinitePlaceValuationNatCastLeOne_M90777
import P.LogAbsNormNonneg_M37465

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem order_six_mul_prime_mul_eq_zero {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {l p m : ℕ} (hl : l.Prime) (hw : w.valuation L (l : L) < 1) (abv_100 : ¬ l ∣ 6 * p) (hm : ¬ l ∣ m) :
    finite_place_order w (6 * p * m : L) = 0 := by
  have h : ¬ l ∣ 6 * p * m := fun h => (hl.dvd_mul.mp h).elim abv_100 hm
  have := finite_place_order_zero_of_not_dvd hl hw h
  push_cast at this
  exact this

theorem order_six_mul_prime_eq_zero {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {l p : ℕ} (hl : l.Prime) (hw : w.valuation L (l : L) < 1) (abv_100 : ¬ l ∣ 6 * p) :
    finite_place_order w (6 * p : L) = 0 := by
  have := finite_place_order_zero_of_not_dvd hl hw abv_100
  push_cast at this
  exact this

theorem elliptic_frame_height_estimate (hIM : inertia_moves_embedding_of_dvd_discr) (h_le_4780 : weierstrass_scaling_condition_1) {F : Type}
    [Field F] [NumberField F] {W : WeierstrassCurve F} {p d : ℕ} [Fact p.Prime] {L : Type} [Field L]
    [NumberField L] (f : Frame W p L) (hW : weierstrass_field_generator_condition W p) (hd : finrank ℚ F ≤ d)
    (hp : 10 ^ 40 ≤ p) (Ψ : (F →+* L) → (F →+* L) → Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M : (F →+* L) → (F →+* L) → ℕ)
    (hΨ : ∀ a b, a ≠ b → (Ψ a b).card ≤ 6 * d ^ 2 + 2 ∧
      (∀ ψ ∈ Ψ a b, ψ.det ≠ 0 ∧ residue_matrix_period_condition ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), finite_place_order w (6 * p * M a b : L) = 0 →
        0 ≤ finite_place_order w (a (jInv_1 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ a b, ((f.S s a).adjugate * ψ).trace = 0)
    (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime ∧ (l : ℤ) ∣ discr F ∧ ¬ l ∣ 6 * p ∧
      (∀ a b, a ≠ b → ¬ l ∣ M a b) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal → v.valuation F (jInv_1 W) ≤ 1) :
    ∑ l ∈ P, log l ≤ (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) *
      (16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv_1 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)) := by
  classical
  have : IsGalois ℚ L := f.exists_galois_extension_of_solution
  have eva_108 : Nonempty (F →+* L) := f.embeds
  have : Finite (F →+* L) := finite_residue_embeddings (L := L) F
  let : Fintype (F →+* L) := Fintype.ofFinite _
  obtain ⟨T, r, hT, hsum⟩ := exists_finite_place_approximation (L := L) P (fun l hl => (hP l hl).1)
  set C : ℝ := 16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv_1 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)
  have h_loc_19600 : 0 ≤ ht (jInv_1 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_le_7154 : 0 ≤ log (p : ℝ) :=
    log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have analytic_geometry : 0 ≤ C := by positivity
  have h_loc_11313 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hlo_102 : ∀ w, ∃ k : (F →+* L) × (F →+* L) × Matrix (Fin 2) (Fin 2) (ZMod p), w ∈ T →
      k.1 ≠ k.2.1 ∧ k.2.2 ∈ Ψ k.1 k.2.1 ∧ ∃ s : L ≃ₐ[ℚ] L,
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp k.1 = k.2.1 ∧
          ((f.S s k.1).adjugate * k.2.2).trace = 0 := by
    intro w
    by_cases hw : w ∈ T
    · obtain ⟨h_loc_13194, hrw⟩ := hT w hw
      obtain ⟨hl, hdisc, h_arg_2973, h_le_912, h_loc_23654⟩ := hP _ h_loc_13194
      obtain ⟨s, a, hs, homogeneous_component_mem_move⟩ := hIM F L (r w) w eva_108 hl hdisc hrw
      have hab : a ≠ (s : L →+* L).comp a := fun h => homogeneous_component_mem_move h.symm
      obtain ⟨ψ, hψ, trace_bound_of_entry_bounds⟩ := (hΨ a _ hab).2.2 w s
        (order_six_mul_prime_mul_eq_zero hl hrw h_arg_2973 (h_le_912 _ _ hab)) (order_nonneg_of_integral_at_prime a hrw h_loc_23654) hs rfl
      exact ⟨(a, (s : L →+* L).comp a, ψ), fun _ => ⟨hab, hψ, s, hs, rfl, trace_bound_of_entry_bounds⟩⟩
    · obtain ⟨a⟩ := eva_108
      exact ⟨(a, a, 0), fun h => absurd h hw⟩
  choose κ hκ using hlo_102
  have hlo_133 : ∀ k ∈ T.image κ, (∑ w ∈ T with κ w = k,
      (finite_place_order w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ C := by
    intro k hk
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hab, hψ, -⟩ := hκ w₀ hw₀
    obtain ⟨dif_105, h_loc_14297⟩ := (hΨ _ _ hab).2.1 _ hψ
    refine large_prime_frame_estimate h_le_4780 f hW hd hp hab dif_105 h_loc_14297 _ r ?_
    intro w hw
    obtain ⟨h_mem_1890, h_le_3285⟩ := Finset.mem_filter.mp hw
    obtain ⟨h_loc_13194, hrw⟩ := hT w h_mem_1890
    obtain ⟨hl, -, h_arg_2973, -, h_loc_23654⟩ := hP _ h_loc_13194
    have hw' := hκ w h_mem_1890
    rw [h_le_3285] at hw'
    obtain ⟨-, -, s, hs, hsab, trace_bound_of_entry_bounds⟩ := hw'
    exact ⟨hl, hrw, order_six_mul_prime_eq_zero hl hrw h_arg_2973, order_nonneg_of_integral_at_prime _ hrw h_loc_23654, s, hs, hsab, trace_bound_of_entry_bounds⟩
  have h_loc_15242 : ((T.image κ).card : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) := by
    set U := (Finset.univ : Finset ((F →+* L) × (F →+* L))).filter (fun norm_bound_operator_action => norm_bound_operator_action.1 ≠ norm_bound_operator_action.2)
    have hsub : T.image κ ⊆ U.biUnion (fun norm_bound_operator_action => (Ψ norm_bound_operator_action.1 norm_bound_operator_action.2).image (fun ψ => (norm_bound_operator_action.1, norm_bound_operator_action.2, ψ))) := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hab, hψ, -⟩ := hκ w hw
      rw [Finset.mem_biUnion]
      exact ⟨((κ w).1, (κ w).2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
        Finset.mem_image.mpr ⟨_, hψ, rfl⟩⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul U _ (6 * d ^ 2 + 2)
      (fun norm_bound_operator_action hab => Finset.card_image_le.trans (hΨ _ _ (Finset.mem_filter.mp hab).2).1))
    have hhom : Fintype.card (F →+* L) ≤ finrank ℚ F := by
      rw [← Nat.card_eq_fintype_card]
      exact card_embeddings_le_finrank (L := L) F
    have hU : U.card ≤ finrank ℚ F ^ 2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, sq]
      exact Nat.mul_le_mul hhom hhom
    have h2 : (T.image κ).card ≤ finrank ℚ F ^ 2 * (6 * d ^ 2 + 2) :=
      h1.trans (Nat.mul_le_mul_right _ hU)
    exact_mod_cast h2
  have h_loc_3471 : ∑ l ∈ P, log (l : ℝ) =
      (∑ w ∈ T, (finite_place_order w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L := by
    rw [hsum, mul_div_cancel_left₀ _ h_loc_11313.ne']
  rw [h_loc_3471, ← Finset.sum_fiberwise_of_maps_to (g := κ) (t := T.image κ)
    (fun w hw => Finset.mem_image_of_mem κ hw), Finset.sum_div]
  calc _ ≤ ∑ k ∈ T.image κ, C := Finset.sum_le_sum hlo_133
    _ = (T.image κ).card * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h_loc_15242 analytic_geometry

end Corollaries_1.SubspaceDegree
