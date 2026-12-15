module
public import P.BasisCoordinatesMod_M45971

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field
open Ari_102 PrimeLocalAnalysis

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def extend_residue_coordinates (s : ℕ) {N N₁ : ℕ} (x : mem_of_coordinate_extension D N) (r : mem_of_coordinate_extension D (N₁ / s)) : mem_of_coordinate_extension D N₁ :=
  fun j => (((x j).val % s + s * (r j).val : ℕ) : ZMod N₁)

def quotient_scale_coordinate (s : ℕ) {N N₁ : ℕ} (x : mem_of_coordinate_extension D N) (r : mem_of_coordinate_extension D (N₁ / s)) : mem_of_coordinate_extension D (N / s) :=
  fun j => (((x j).val / s : ℕ) : ZMod (N / s)) - (((r j).val : ℕ) : ZMod (N / s))

private theorem pos_of_dvd_ne_zero {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : 0 < s :=
  Nat.pos_of_ne_zero fun h => NeZero.ne N₁ (Nat.eq_zero_of_zero_dvd (h ▸ hs₁))

private theorem div_ne_zero_of_dvd {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : N₁ / s ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N₁)) hs₁) (pos_of_dvd_ne_zero hs₁)).ne'

private theorem extend_residue_coordinates_val_1 {s N N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) (x : mem_of_coordinate_extension D N) (r : mem_of_coordinate_extension D (N₁ / s))
    (j : D) : (extend_residue_coordinates s x r j).val = (x j).val % s + s * (r j).val := by
  haveI : NeZero (N₁ / s) := ⟨div_ne_zero_of_dvd hs₁⟩
  have hs0 : 0 < s := pos_of_dvd_ne_zero hs₁
  have hr : (r j).val + 1 ≤ N₁ / s := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s = s * ((r j).val + 1) := by ring
      _ ≤ s * (N₁ / s) := Nat.mul_le_mul_left _ hr
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by linarith)

private theorem quotient_coordinate_val_eq_sub {s N N₁ : ℕ} [NeZero N] (hs : s ∣ N) {x : mem_of_coordinate_extension D N} {r : mem_of_coordinate_extension D (N₁ / s)} {j : D}
    (h : (r j).val ≤ (x j).val / s) : (quotient_scale_coordinate s x r j).val = (x j).val / s - (r j).val := by
  have hs0 : 0 < s := pos_of_dvd_ne_zero hs
  have hb : (x j).val / s < N / s :=
    (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (x j).val_lt)
  unfold quotient_scale_coordinate
  rw [← Nat.cast_sub h]
  exact ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hb)

private theorem residue_quotient_coordinate_decomposition {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : mem_of_coordinate_extension D N × mem_of_coordinate_extension D (N₁ / s) => (extend_residue_coordinates s p.1 p.2, quotient_scale_coordinate s p.1 p.2) := by
  have hs0 : 0 < s := pos_of_dvd_ne_zero hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [extend_residue_coordinates_val_1 hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      simp only [extend_residue_coordinates_val_1 hs₁, em] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have h_loc_5812 : r = r' := funext hr
    subst h_loc_5812
    have hx : ∀ j, x j = x' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [extend_residue_coordinates_val_1 hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      have e2 := congrFun h2 j
      simp only [quotient_scale_coordinate, sub_left_inj] at e2
      have hb : ∀ y : mem_of_coordinate_extension D N, (y j).val / s < N / s := fun y =>
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have exists_valuation_witnesses := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at exists_valuation_witnesses
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em, exists_valuation_witnesses]
    exact Prod.ext (funext hx) rfl
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [mem_of_coordinate_extension, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, key]

private theorem measure_residue_lt_le_ratio {N : ℕ} [NeZero N] (N₁ : ℕ) :
    complex_function_condition_2.thi_100 (fun a : ZMod N => a.val < N₁) ≤ (N₁ : ℝ) / N := by
  unfold complex_function_condition_2.thi_100
  rw [ZMod.card]
  gcongr
  norm_cast
  calc _ ≤ (Finset.range N₁).card := by
        refine Finset.card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective N).injOn
        intro a ha
        simpa using ha
    _ = N₁ := Finset.card_range N₁

theorem extend_residue_coordinates_mod {s N N₁ : ℕ} [NeZero N] [NeZero N₁] (hs : s ∣ N) (hs₁ : s ∣ N₁)
    (x : mem_of_coordinate_extension D N) (r : mem_of_coordinate_extension D (N₁ / s)) (j : D) :
    (extend_residue_coordinates s x r j).val % s = (x j).val % s := by
  rw [extend_residue_coordinates_val_1 hs₁]
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem independent_coordinate_extension {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : characteristic_locus → mem_of_coordinate_extension D N} {R₁ : characteristic_locus → mem_of_coordinate_extension D (N₁ / s)} (hL : siegel_uniformization_1 L)
    (hR : siegel_uniformization_1 R₁) (h_loc_16342 : Indep L R₁) :
    siegel_uniformization_1 (exi_114 (fun ω => extend_residue_coordinates s (L ω) (R₁ ω)) fun ω => quotient_scale_coordinate s (L ω) (R₁ ω)) := by
  have hp : siegel_uniformization_1 (exi_114 L R₁) := uniform_pair_iff.mpr ⟨hL, hR, h_loc_16342⟩
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv hp (Equiv.ofBijective _ (residue_quotient_coordinate_decomposition (D := D) hs hs₁))

theorem uniform_extension_of_indep {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : characteristic_locus → mem_of_coordinate_extension D N} {R₁ : characteristic_locus → mem_of_coordinate_extension D (N₁ / s)} (hL : siegel_uniformization_1 L)
    (hR : siegel_uniformization_1 R₁) (h_loc_16342 : Indep L R₁) {Θ : Type} {W : characteristic_locus → Θ} (hW : Indep (exi_114 L R₁) W) :
    siegel_uniformization_1 (exi_114 (fun ω => extend_residue_coordinates s (L ω) (R₁ ω)) fun ω => quotient_scale_coordinate s (L ω) (R₁ ω)) ∧
      Indep (exi_114 (fun ω => extend_residue_coordinates s (L ω) (R₁ ω)) fun ω => quotient_scale_coordinate s (L ω) (R₁ ω)) W := by
  refine ⟨independent_coordinate_extension hs hs₁ hL hR h_loc_16342, Indep.mono hW (fun ω ω' h => ?_) (fun _ _ h => h)⟩
  simp only [Prod.mk.injEq] at h
  show (extend_residue_coordinates s (L ω) (R₁ ω), quotient_scale_coordinate s (L ω) (R₁ ω)) = (extend_residue_coordinates s (L ω') (R₁ ω'), quotient_scale_coordinate s (L ω') (R₁ ω'))
  rw [h.1, h.2]

theorem residue_lift_uniformization (b : Module.Basis D ℤ O) {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : characteristic_locus → mem_of_coordinate_extension D N} {R₁ : characteristic_locus → mem_of_coordinate_extension D (N₁ / s)}
    (hL : siegel_uniformization_1 L) (hR : siegel_uniformization_1 R₁) (h_loc_16342 : Indep L R₁) :
    thi_100 (fun ω => exists_uniform_adjoint_residual_bound b (L ω) ≠ exists_uniform_adjoint_residual_bound b (extend_residue_coordinates s (L ω) (R₁ ω)) + (s : O) * exists_uniform_adjoint_residual_bound b (quotient_scale_coordinate s (L ω) (R₁ ω))) ≤
      Fintype.card D * (N₁ : ℝ) / N := by
  have hsub : ∀ ω, exists_uniform_adjoint_residual_bound b (L ω) ≠ exists_uniform_adjoint_residual_bound b (extend_residue_coordinates s (L ω) (R₁ ω)) + (s : O) * exists_uniform_adjoint_residual_bound b (quotient_scale_coordinate s (L ω) (R₁ ω)) →
      ∃ j, (L ω j).val < N₁ := by
    intro ω eva_108
    by_contra hcon
    push_neg at hcon
    refine eva_108 ?_
    have hle : ∀ c, (R₁ ω c).val ≤ (L ω c).val / s := fun c =>
      ((R₁ ω c).val_lt.le.trans (Nat.div_le_div_right (hcon c)))
    simp only [exists_uniform_adjoint_residual_bound, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [extend_residue_coordinates_val_1 hs₁, quotient_coordinate_val_eq_sub hs (hle c)]
    have key : ((L ω c).val : O) = (((L ω c).val % s : ℕ) : O) + (s : O) * (((L ω c).val / s : ℕ) : O) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    simp only [zsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hle c), Int.cast_add, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast]
    linear_combination (b c) * key
  refine (ResidueSums.event_functional_mono hsub).trans ?_
  have hU : PrimeLocalAnalysis.thi_100 (fun ω => ∃ j, (L ω j).val < N₁) ≤ ∑ j, PrimeLocalAnalysis.thi_100 (fun ω => (L ω j).val < N₁) := by
    unfold PrimeLocalAnalysis.thi_100
    have : {ω | ∃ j, (L ω j).val < N₁} = ⋃ j, {ω | (L ω j).val < N₁} := by ext; simp
    rw [this]
    exact MeasureTheory.measureReal_iUnion_fintype_le _
  refine hU.trans ?_
  have hL' : siegel_uniformization_1 (fun ω j => (fun j ω => L ω j) j ω) := hL
  have h_loc_18213 : ∀ j, PrimeLocalAnalysis.thi_100 (fun ω => (L ω j).val < N₁) ≤ (N₁ : ℝ) / N := by
    intro j
    rw [FiniteMeasureModels.uniform_event_pullback_eq ((joint_iff_marginals_and_independence.mp hL').1 j) (fun a : ZMod N => a.val < N₁)]
    exact measure_residue_lt_le_ratio N₁
  calc ∑ j, PrimeLocalAnalysis.thi_100 (fun ω => (L ω j).val < N₁) ≤ ∑ _j : D, (N₁ : ℝ) / N :=
        Finset.sum_le_sum fun j _ => h_loc_18213 j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end com_125.Field
