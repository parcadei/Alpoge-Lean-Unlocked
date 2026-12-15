import P.AdmissiblePairOfWeightNonpos_M74285
import P.TendstoOfFlatValuationTransfer_M30314

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace residue_average_dist_bound

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n : ℕ}

def exists_embedding_tensor_retraction {N : ℕ} (E : characteristic_locus → Fin (n + 1) → ZMod N) (T : Finset (Fin (n + 1))) : characteristic_locus → T → ZMod N :=
  fun ω b => E ω b

theorem indep_coordinate_of_not_mem {N : ℕ} [NeZero N] {Δ : Type} {E : characteristic_locus → Fin (n + 1) → ZMod N} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E)
    (h_subset_72 : Indep E Z) {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Indep (fun ω => E ω b) (exi_114 (exists_embedding_tensor_retraction E T) Z) :=
  indep_coordinate_complement (siegel_uniformization_1.indep_of_distinct_indices (E := fun α ω => E ω α) hE (i := fun t : T => t.1) fun t h => hb (h ▸ t.2))
    (h_subset_72.mono (fun _ _ e => congrArg (fun f : Fin (n + 1) → ZMod N => (f b, fun t : T => f t)) e) fun _ _ e => e)

theorem uniformization_coordinate_shift {N : ℕ} [NeZero N] {E : characteristic_locus → Fin (n + 1) → ZMod N} (hE : siegel_uniformization_1 E) (i : Fin n) (v : ℤ) :
    siegel_uniformization_1 (admissible_pair_of_weight_nonpos E i v) := by
  let f : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e e' => by
      funext a
      by_cases ha : a = i <;> simp [ha]
      ring
  have hs : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne'
  have hf : Function.Surjective f := fun u => by
    refine ⟨fun b => (Fin.snoc u 0 : Fin (n + 1) → ZMod N) b -
      if b = i.castSucc then v * (Fin.snoc u 0 : Fin (n + 1) → ZMod N) i.succ else 0, ?_⟩
    funext a
    by_cases ha : a = i <;> simp [f, ha, hs, Fin.castSucc_inj]
  exact hE.comp (prime_condition_of_surjective f hf)

variable {l : ℝ≥0} {η : ℝ} {D : CommonMeasureFamily W}

theorem scaled_lift_mem_polar_and_bounded (L : FiltrationBreakpoints D η l) (to_homogeneous_elimination_data : PrimeLocalAnalysis.HomogeneousEliminationData p η l) {j : ℕ} (hj : j ≤ n) {E : characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 E) : mem_polar_cone_1 (scale_tolerance η l • (L.G j).up n E) ∧ bou_100 E (scale_tolerance η l • (L.G j).up n E) :=
  have h := ((L.good j).lifted_filtration_properties to_homogeneous_elimination_data hj).1
  ⟨(h.preserved_under_nonneg_shift E hE).smul _, bounded_and_zero_smul (h.eqv.exists_base_coordinates_of_galois_stable_line hE) _⟩

theorem matrix_coordinate_relation (h_loc_18057 : character_sum_eq_term_add_erase) (h_arg_8095 : filtration_interpolation_translation) (L : FiltrationBreakpoints D η l) {k : ℕ} {c : Fin k → ℤ}
    {E : characteristic_locus → Fin (n + 1) → ZMod (p ^ n)} {Δ : Type} {Z : characteristic_locus → Δ} {y : Fin k → W.M.F} (J : Fin n → W.M.F)
    (blo_104 : ∀ a, J a = scale_tolerance η l • (L.G (n - a)).up n fun ω => E ω a.castSucc) (to_homogeneous_elimination_data : PrimeLocalAnalysis.HomogeneousEliminationData p η l)
    (hc : Function.Injective fun a => (c a : ZMod p)) (hE : siegel_uniformization_1 E) (h_subset_72 : Indep E Z) (hy : ∀ v, bou_100 Z (y v))
    (T : Finset (Fin n)) : int_109 p c (fun v => prime_power_fiber_scaling_finset_sum T J ⊞₂ y v) 0 = (k : ℝ≥0) • prime_power_fiber_scaling_finset_sum T J ⊞₂ int_109 p c y 0 := by
  have hunif : ∀ b : Fin (n + 1), siegel_uniformization_1 fun ω => E ω b := fun b => siegel_uniformization_1.tendsto_of_flat_valuation_transfer (E := fun α ω => E ω α) hE b
  have h_mem_2078 : ∀ a, mem_polar_cone_1 (J a) ∧ bou_100 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [blo_104]; exact scaled_lift_mem_polar_and_bounded L to_homogeneous_elimination_data (Nat.sub_le n a) (hunif _)
  have hind : joint_observable_condition fun a (ω : characteristic_locus) => E ω (Fin.castSucc a) :=
    (joint_iff_marginals_and_independence.1 (siegel_uniformization_1.exists_integral_reindexing (E := fun α ω => E ω α) hE (Fin.castSucc_injective n))).2
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  induction T using Finset.induction_on with
  | empty => simp [prime_power_fiber_scaling_finset_sum]
  | insert a T ha ih =>
    have hi : Indep (fun ω => E ω a.castSucc) (exi_114 (exists_embedding_tensor_retraction E (T.image Fin.castSucc)) Z) :=
      indep_coordinate_of_not_mem hE h_subset_72 (by simpa [Fin.castSucc_inj] using ha)
    have hT : bou_100 (exi_114 (exists_embedding_tensor_retraction E (T.image Fin.castSucc)) Z) (prime_power_fiber_scaling_finset_sum T J) := (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun b hb =>
      (h_mem_2078 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
    have hy' : ∀ v, bou_100 (exi_114 (exists_embedding_tensor_retraction E (T.image Fin.castSucc)) Z) (y v) := fun v =>
      (hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2
    have hH : bou_100 (exi_114 (exists_embedding_tensor_retraction E (T.image Fin.castSucc)) Z) (int_109 p c y 0) := bounded_interpolate_at_int hc' hy' 0
    rw [h_loc_18057 hind (fun b => h_mem_2078 b) (Finset.mem_insert_self a T), Finset.erase_insert ha]
    simp only [fun v => (indep_dist_and_assoc hi (h_mem_2078 a).1 (h_mem_2078 a).2 hT (hy' v)).2.symm]
    rw [blo_104 a, h_arg_8095 L to_homogeneous_elimination_data (Nat.sub_le n a) hc (hunif _) hi (fun v => exists_uniform_witt_bound_1 hT (hy' v)) _ 0, ih, smul_metric_cone_box,
      mul_smul, ← blo_104 a]
    exact (indep_dist_and_assoc hi ((h_mem_2078 a).1.smul k) (bounded_and_zero_smul (h_mem_2078 a).2 k) (bounded_and_zero_smul hT k) hH).2

end residue_average_dist_bound

open residue_average_dist_bound in
theorem residue_average_dist_bound_of_conditions (h_loc_18057 : character_sum_eq_term_add_erase) (h_arg_8095 : filtration_interpolation_translation) (h_arg_8208 : prime_residue_bound_5) : residue_average_dist_bound := by
  intro p _ _ W _ n k l t η Δ D L c E Z y i to_homogeneous_elimination_data ht hη hk hlk hc hE h_subset_72 hy
  have hunif : ∀ b : Fin (n + 1), siegel_uniformization_1 fun ω => E ω b := fun b => siegel_uniformization_1.tendsto_of_flat_valuation_transfer (E := fun α ω => E ω α) hE b
  have combine_arithmetic_bounds := i.isLt
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin n), ∀ a, a ∈ O ↔ a ≠ i ∧ (a : ℕ) ≠ i + 1 :=
    ⟨Finset.univ.filter fun a => a ≠ i ∧ (a : ℕ) ≠ i + 1, fun a => by simp⟩
  have hsucc : i.succ ∉ O.image Fin.castSucc := by
    simp only [Finset.mem_image, hO, not_exists, not_and]
    intro a ha e
    exact ha.2 (by simpa [Fin.ext_iff] using e)
  have hcast : i.castSucc ∉ insert i.succ (O.image Fin.castSucc) := by
    simp only [Finset.mem_insert, Finset.mem_image, hO, not_or, not_exists, not_and]
    exact ⟨(Fin.castSucc_lt_succ : i.castSucc < i.succ).ne, fun a ha e => ha.1 (Fin.castSucc_injective n e)⟩
  have h₁₂ : Indep (fun ω => E ω i.castSucc)
      (exi_114 (fun ω => E ω i.succ) (exi_114 (exists_embedding_tensor_retraction E (O.image Fin.castSucc)) Z)) :=
    (indep_coordinate_of_not_mem hE h_subset_72 hcast).mono (fun _ _ e => e) fun _ _ e =>
      Prod.ext (congrFun (Prod.ext_iff.1 e).1 ⟨i.succ, Finset.mem_insert_self _ _⟩)
        (Prod.ext (funext fun b => congrFun (Prod.ext_iff.1 e).1 ⟨b, Finset.mem_insert_of_mem b.2⟩)
          (Prod.ext_iff.1 e).2)
  have hind : Indep (exi_114 (fun ω => E ω i.castSucc) fun ω => E ω i.succ)
      (exi_114 (exists_embedding_tensor_retraction E (O.image Fin.castSucc)) Z) := (h₁₂.indep_pair_reassoc (indep_coordinate_of_not_mem hE h_subset_72 hsucc)).1
  have height_linear_forms_le : siegel_uniformization_1 (exi_114 (fun ω => E ω i.castSucc) fun ω => E ω i.succ) :=
    uniform_pair_iff.2 ⟨hunif _, hunif _, h₁₂.mono (fun _ _ e => e) fun _ _ e => (Prod.ext_iff.1 e).1⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ → W.M.F, ∀ s, x s = scale_tolerance η l • (L.G (n - (i + 1) + 1)).up n
      (homogeneous_gluing_base_change (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) s) ⊞₂
        scale_tolerance η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := ⟨_, fun _ => rfl⟩
  obtain ⟨J, blo_104⟩ : ∃ J : Fin n → W.M.F, ∀ a, J a = scale_tolerance η l • (L.G (n - a)).up n fun ω => E ω a.castSucc :=
    ⟨_, fun _ => rfl⟩
  have h_mem_2078 : ∀ a, mem_polar_cone_1 (J a) ∧ bou_100 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [blo_104]; exact scaled_lift_mem_polar_and_bounded L to_homogeneous_elimination_data (Nat.sub_le n a) (hunif _)
  have h_loc_14897 : bou_100 (exi_114 (exists_embedding_tensor_retraction E (O.image Fin.castSucc)) Z) (prime_power_fiber_scaling_finset_sum O J) := (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun b hb =>
    (h_mem_2078 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
  have hln : ∀ v : ℤ, (fun ω => admissible_pair_of_weight_nonpos E i v ω i) = homogeneous_gluing_base_change (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v :=
    fun v => by funext ω; simp [admissible_pair_of_weight_nonpos, homogeneous_gluing_base_change]
  have h_loc_23767 : ∀ v, bou_100 (exi_114 (fun ω => E ω i.castSucc) fun ω => E ω i.succ) (x v) := fun v => by
    have hS := ((joint_iff_marginals_and_independence (E := fun a ω => admissible_pair_of_weight_nonpos E i v ω a)).1 (uniformization_coordinate_shift hE i v)).1 i
    rw [hln] at hS
    rw [hx]
    refine exists_uniform_witt_bound_1 ((scaled_lift_mem_polar_and_bounded L to_homogeneous_elimination_data (by omega) hS).2.mono fun ω ω' e => ?_)
      ((scaled_lift_mem_polar_and_bounded L to_homogeneous_elimination_data (by omega) (hunif _)).2.mono fun _ _ e => (Prod.ext_iff.1 e).2)
    simp only [homogeneous_gluing_base_change, exi_114, Prod.mk.injEq] at e ⊢
    rw [e.1, e.2]
  have hsplit : ∀ v : ℤ, mem_polar_cone_1 (x v) ∧ truncated_geometric_transform L n (admissible_pair_of_weight_nonpos E i v) = x v ⊞₂ prime_power_fiber_scaling_finset_sum O J := fun v => by
    obtain ⟨hS, h_le_6181⟩ := (joint_iff_marginals_and_independence (E := fun a ω => admissible_pair_of_weight_nonpos E i v ω a)).1 (uniformization_coordinate_shift hE i v)
    obtain ⟨lift_paired_indices, h_lt_451⟩ : ∃ lift_paired_indices : Fin n → W.M.F, lift_paired_indices = fun a : Fin n => scale_tolerance η l • (L.G (n - a)).up n fun ω => admissible_pair_of_weight_nonpos E i v ω a :=
      ⟨_, rfl⟩
    have hm : ∀ a, mem_polar_cone_1 (lift_paired_indices a) ∧ bou_100 (fun ω => admissible_pair_of_weight_nonpos E i v ω a) (lift_paired_indices a) := fun a => by
      rw [h_lt_451]; exact scaled_lift_mem_polar_and_bounded L to_homogeneous_elimination_data (Nat.sub_le n a) (hS a)
    obtain ⟨𝒦, h_loc_5357, hmem, hN⟩ := exists_pairing_cone_subset_polar h_le_6181 hm
    have h_loc_14190 : truncated_geometric_transform L n (admissible_pair_of_weight_nonpos E i v) = prime_power_fiber_scaling_finset_sum Finset.univ lift_paired_indices := by rw [h_lt_451]; rfl
    have hon : lift_paired_indices i = scale_tolerance η l • (L.G (n - (i + 1) + 1)).up n
        (homogeneous_gluing_base_change (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v) := by
      rw [h_lt_451]; dsimp only
      rw [hln, show n - (↑i + 1) + 1 = n - ↑i by omega]
    have h_loc_12522 : prime_power_fiber_scaling_finset_sum O lift_paired_indices = prime_power_fiber_scaling_finset_sum O J := by
      simp only [prime_power_fiber_scaling_finset_sum]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      rw [h_lt_451, blo_104]
      simp [admissible_pair_of_weight_nonpos, ((hO a).1 (Finset.mem_toList.1 ha)).1]
    rw [h_loc_14190, h_loc_18057 h_le_6181 hm (Finset.mem_univ i)]
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · have hi' : (⟨i + 1, h⟩ : Fin n) ∈ Finset.univ.erase i :=
        Finset.mem_erase.2 ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have h_mem_588 : (Finset.univ.erase i).erase ⟨i + 1, h⟩ = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO, ne_eq, Fin.ext_iff]
        tauto
      have h_loc_14253 : lift_paired_indices ⟨i + 1, h⟩ = scale_tolerance η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := by
        rw [h_lt_451]
        simp only [admissible_pair_of_weight_nonpos, show (⟨i + 1, h⟩ : Fin n) ≠ i by simp [Fin.ext_iff], ↓reduceIte]
        rfl
      have hxv : x v = lift_paired_indices i ⊞₂ lift_paired_indices ⟨i + 1, h⟩ := by rw [hx, hon, h_loc_14253]
      refine ⟨hxv ▸ hN _ (h_loc_5357.box _ (hmem i) _ (hmem _)), ?_⟩
      rw [h_loc_18057 h_le_6181 hm hi', ← AdditivePairingCone.indep_pair_reassoc h_loc_5357 (hmem i) (hmem _)
        (BoxCone.prime_power_fiber_scaling_finset_sum ⟨h_loc_5357.zero, h_loc_5357.smul, h_loc_5357.box⟩ fun a _ => hmem a), h_mem_588, h_loc_12522, hxv]
    · have h_mem_588 : Finset.univ.erase i = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO]
        exact ⟨fun ha => ⟨ha, by have := a.isLt; omega⟩, And.left⟩
      have hxv : x v = lift_paired_indices i := by
        rw [hx, ← hon, show n - (↑i + 1) = 0 by omega, L.zero]
        simp only [ReductionCompatible.up, MetricCone.smul_zero_1, box_zero_eq_top]
      exact ⟨hxv ▸ hN _ (hmem i), by rw [h_mem_588, h_loc_12522, hxv]⟩
  have hlo_102 : ∀ (v : ℤ) (w : W.M.F), bou_100 Z w → truncated_geometric_transform L n (admissible_pair_of_weight_nonpos E i v) ⊞₂ w = x v ⊞₂ (prime_power_fiber_scaling_finset_sum O J ⊞₂ w) :=
    fun v w hw => by
      rw [(hsplit v).2]
      exact (indep_dist_and_assoc hind (hsplit v).1 (h_loc_23767 v) h_loc_14897 (hw.mono fun _ _ e => (Prod.ext_iff.1 e).2)).2.symm
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  have hH : bou_100 Z (int_109 p c y 0) := bounded_interpolate_at_int hc' hy 0
  have h_loc_17408 : ∀ v, bou_100 (exi_114 (exists_embedding_tensor_retraction E (O.image Fin.castSucc)) Z) (prime_power_fiber_scaling_finset_sum O J ⊞₂ y v) := fun v =>
    exists_uniform_witt_bound_1 h_loc_14897 ((hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have h_loc_7251 := h_arg_8208 L to_homogeneous_elimination_data (by omega) hk hc height_linear_forms_le hind h_loc_17408 hx 0
  have matrix_comparison_of_local_data : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (fun v => truncated_geometric_transform L n (admissible_pair_of_weight_nonpos E i (c v)) ⊞₂ y v) = fun v => x (c v) ⊞₂ (prime_power_fiber_scaling_finset_sum O J ⊞₂ y v) from
      funext fun v => hlo_102 _ _ (hy v), h_loc_7251.1, matrix_coordinate_relation h_loc_18057 h_arg_8095 L J blo_104 to_homogeneous_elimination_data hc hE h_subset_72 hy O,
    hlo_102 0 _ (bounded_and_zero_smul hH _), smul_metric_cone_box, smul_metric_cone_box, smul_smul, inv_mul_cancel₀ matrix_comparison_of_local_data, one_smul]
  refine (dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, add_zero,
    show x 0 = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • x 0 by rw [smul_smul, inv_mul_cancel₀ matrix_comparison_of_local_data, one_smul], dist_smul_smul_1,
    NNReal.coe_inv, NNReal.coe_natCast]
  have h_loc_23798 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_lt_556 : η * t ^ 2 ≤ 1 := by
    calc η * t ^ 2 ≤ t⁻¹ ^ 2 * t ^ 2 := by gcongr
      _ = 1 := by field_simp
  have hsq : dist (int_109 p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ^ 2 * t ^ 2 ≤ (2 * k) ^ 2 := by
    rw [h_loc_7251.2, specialize_at_vanishing_parameter, lo]
    have h_loc_15122 : (l : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ l.2 hlk 2
    calc (((l : ℝ) * (1 + η / 2)) ^ 2 - ((l : ℝ) * (1 - η / 4)) ^ 2) * t ^ 2 =
          ((l : ℝ) ^ 2 * (η * t ^ 2)) * (3 / 2 + 3 * η / 16) := by ring
      _ ≤ ((l : ℝ) ^ 2 * 1) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left h_lt_556 (sq_nonneg _))
          (by linarith [to_homogeneous_elimination_data.eta_lt_quarter]) (by linarith [to_homogeneous_elimination_data.eta_pos]) (by positivity)
      _ ≤ (2 * k) ^ 2 := by nlinarith
  have h_diff_20 : dist (int_109 p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ 2 * k / t := by
    rw [le_div_iff₀ ht]
    nlinarith [dist_nonneg (x := int_109 p c (fun v => x (c v)) 0) (y := (k : ℝ≥0) • x 0)]
  calc (k : ℝ)⁻¹ * dist (int_109 p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ (k : ℝ)⁻¹ * (2 * k / t) :=
        mul_le_mul_of_nonneg_left h_diff_20 (by positivity)
    _ = 2 / t := by field_simp

end w_arith.E.PrimePowerResidues
