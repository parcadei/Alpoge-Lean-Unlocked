module

public import P.Core_M98568

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ResidueSums
open FiniteMeasureModels

variable {Γ Δ Θ : Type}

theorem frame_weight_nonneg (A : characteristic_locus → Prop) : 0 ≤ thi_100 A := FiniteMeasureModels.frame_weight_nonneg A
theorem event_weight_le_one (A : characteristic_locus → Prop) : thi_100 A ≤ 1 := FiniteMeasureModels.event_weight_le_one A
theorem event_functional_mono {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B :=
  measureReal_mono fun ω => h ω
theorem frame_matrix_congr {A B : characteristic_locus → Prop} (h : ∀ ω, A ω ↔ B ω) : thi_100 A = thi_100 B := FiniteMeasureModels.frame_matrix_congr h
theorem measure_eq_zero_of_forall_not_1 {A : characteristic_locus → Prop} (h : ∀ ω, ¬A ω) : thi_100 A = 0 := measure_eq_zero_of_forall_not h
theorem uniform_probability_true : thi_100 (fun _ => True) = 1 := probability_eq_one_of_forall fun _ => trivial
theorem complement_bound_mono {A B : characteristic_locus → Prop} {τ : ℝ} (hB : thi_100 (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    thi_100 (fun ω => ¬A ω) ≤ τ :=
  (event_functional_mono fun ω hA hB => hA (h ω hB)).trans hB
theorem measure_le_add_of_cover {A B C : characteristic_locus → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : thi_100 A ≤ thi_100 B + thi_100 C :=
  (event_functional_mono (B := fun ω => B ω ∨ C ω) fun ω hA =>
    not_not.1 fun hn => h ω (hn ∘ Or.inl) (hn ∘ Or.inr) hA).trans (measureReal_union_le _ _)
theorem event_probability_le_of_disagreement (Z Z' : characteristic_locus → Γ) (P : Γ → Prop) :
    thi_100 (fun ω => P (Z ω)) ≤ thi_100 (fun ω => P (Z' ω)) + thi_100 fun ω => Z ω ≠ Z' ω :=
  measure_le_add_of_cover fun ω h₁ h₂ h₃ => h₁ (by rwa [← not_not.1 h₂])
theorem abs_prob_sub_le_prob_ne (Z Z' : characteristic_locus → Γ) (P : Γ → Prop) :
    |thi_100 (fun ω => P (Z ω)) - thi_100 fun ω => P (Z' ω)| ≤ thi_100 fun ω => Z ω ≠ Z' ω := by
  have h₁ := event_probability_le_of_disagreement Z Z' P
  have h₂ := event_probability_le_of_disagreement Z' Z P
  rw [frame_matrix_congr (B := fun ω => Z ω ≠ Z' ω) fun _ => ne_comm] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem loc_map_two {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.exi_114 h').comp fun c => f c.1 c.2
theorem loc_const (c : Γ) : Loc fun _ : characteristic_locus => c := ⟨∅, fun _ _ _ => rfl⟩
theorem measurable_set_of_local {A : characteristic_locus → Prop} (h : Loc A) : MeasurableSet {ω | A ω} :=
  FiniteMeasureModels.measurable_set_of_local h
theorem frame_mass_partition (A : characteristic_locus → Prop) {B : characteristic_locus → Prop} (hB : Loc B) :
    thi_100 A = thi_100 (fun ω => A ω ∧ B ω) + thi_100 fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (measurable_set_of_local hB)).symm
theorem sum_over_fibers_2 {A : characteristic_locus → Prop} {W : characteristic_locus → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ}
    (hs : ∀ ω, W ω ∈ s) : thi_100 A = ∑ w ∈ s, thi_100 fun ω => A ω ∧ W ω = w :=
  (sum_fiber_measure_eq hW hA fun ω _ => hs ω).symm.trans
    (Finset.sum_congr rfl fun _ _ => frame_matrix_congr fun _ => and_comm)
theorem exists_common_number_field_extension {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset prime_measure_index, DependsOn Z (I : Set prime_measure_index) ∧ DependsOn Z' (I : Set prime_measure_index) :=
  exists_common_finite_support_1 h h'

theorem indep_const_of_loc {Z : characteristic_locus → Γ} (h : Loc Z) : Indep Z fun _ => () := by
  refine ⟨h, loc_const (), fun c z => ?_⟩
  rw [probability_eq_one_of_forall (A := fun _ => () = z) fun _ => Subsingleton.elim _ _, mul_one]
  exact frame_matrix_congr fun _ => and_iff_left (Subsingleton.elim _ _)
theorem indep_of_observable_left {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {Y : characteristic_locus → Θ} (h : Indep Z Z') (hY : observable_relation Y Z) :
    Indep Y Z' := h.mono hY (random_variable_relation_refl Z')
theorem indep_of_observable_relation {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {Y : characteristic_locus → Θ} (h : Indep Z Z') (hY : observable_relation Y Z') :
    Indep Z Y := h.mono (random_variable_relation_refl Z) hY
theorem independent_event_factorization {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    thi_100 (fun ω => P (Z ω) ∧ Z' ω = z) = thi_100 (fun ω => P (Z ω)) * thi_100 fun ω => Z' ω = z :=
  independent_expectation_mul h P (· = z)
theorem expectation_eq_average_constant [Fintype Γ] {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (h : Indep E Z)
    (P : Δ → Γ → Prop) : thi_100 (fun ω => P (Z ω) (E ω)) = 𝔼 c, thi_100 fun ω => P (Z ω) c := by
  rw [sum_over_fibers_2 (loc_map_two h.2.1 hE.1 P) hE.1 (s := Finset.univ) fun _ => Finset.mem_univ _,
    Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [frame_matrix_congr (A := fun ω => P (Z ω) (E ω) ∧ E ω = c) (B := fun ω => P (Z ω) c ∧ E ω = c)
    fun ω => and_congr_left fun e => by rw [e], independent_event_factorization h.symm (fun z => P z c) c, hE.2 c,
    mul_one_div]
open Classical in
theorem event_measure_eq_average [Fintype Γ] {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (P : Γ → Prop) :
    thi_100 (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [expectation_eq_average_constant hE (indep_const_of_loc hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  split_ifs with hc; exacts [probability_eq_one_of_forall fun _ => hc, measure_eq_zero_of_forall_not fun _ => hc]
open Classical in
theorem uniform_probability_le_of_card [Fintype Γ] {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (h : Indep E Z)
    (P : Δ → Γ → Prop) {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    thi_100 (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  obtain ⟨s, hs⟩ := analytic_interpolation_of_height_bound h.2.1
  set t := s.filter fun z => ∃ ω, Z ω = z
  have ht : ∀ ω, Z ω ∈ t := fun ω => Finset.mem_filter.2 ⟨hs ω, ω, rfl⟩
  rw [expectation_eq_average_constant hE h, Finset.expect_eq_sum_div_card, Finset.card_univ]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun c _ => (frame_predicate_rename h.2.1 (fun z => P z c) ht).trans
    (Finset.sum_filter _ _), Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun z => m * thi_100 fun ω => Z ω = z) fun z hz => ?_).trans_eq
    (by rw [← Finset.mul_sum, sum_fiber_measures_eq_one h.2.1 ht, mul_one])
  obtain ⟨ω, rfl⟩ := (Finset.mem_filter.1 hz).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hm ω) (frame_weight_nonneg _)

open Classical in
private theorem exists_event_difference_bound {X : Type} [Fintype X] (k : X → Δ) (f f' : X → Γ) :
    ∃ (e : Equiv.Perm X) (A : Set (Δ × Γ)), (∀ x, k (e x) = k x) ∧
      complex_function_condition_2.thi_100 (fun x => f x ≠ f' (e x)) =
        complex_function_condition_2.thi_100 (fun x => (k x, f' x) ∈ A) - complex_function_condition_2.thi_100 fun x => (k x, f x) ∈ A := by
  let D (e : Equiv.Perm X) := Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  have : Nonempty {e : Equiv.Perm X // ∀ x, k (e x) = k x} := ⟨⟨1, fun _ => rfl⟩⟩
  obtain ⟨⟨e, ke⟩, he⟩ := Finite.exists_min fun e : {e : Equiv.Perm X // ∀ x, k (e x) = k x} =>
    (D e.1).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, k x = k y → f' (e x) ≠ f y := fun x hx y hy hk eq => by
    refine (he ⟨e * Equiv.swap x y, fun z => ?_⟩).not_gt
      (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => (mem _ y).1 (sub hy) ?_⟩)
    · rw [Equiv.Perm.mul_apply, ke, Equiv.swap_apply_def]
      split_ifs with h₁ h₂ <;> [simp [h₁, hk]; simp [h₂, hk]; rfl]
    · rcases eq_or_ne z x with rfl | hzx
      · exact hx
      rcases eq_or_ne z y with rfl | hzy
      · exact hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, eq]
  let A : Set (Δ × Γ) := (fun x => (k x, f' (e x))) '' (D e : Set X)
  have split : (Finset.univ.filter fun x => (k (e x), f' (e x)) ∈ A) =
      D e ∪ Finset.univ.filter fun x => (k x, f x) ∈ A := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter_univ, ke]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have disjoint_span_image_1 : Disjoint (D e) (Finset.univ.filter fun x => (k x, f x) ∈ A) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key y hy x hx (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  refine ⟨e, A, ke, ?_⟩
  rw [← measure_comp_equiv e fun x => (k x, f' x) ∈ A, eq_sub_iff_add_eq]
  unfold complex_function_condition_2.thi_100
  rw [← add_div, ← Nat.cast_add]; congr 2
  convert (Finset.card_union_of_disjoint disjoint_span_image_1).symm.trans (congrArg Finset.card split.symm)
open Classical in
theorem exists_residue_approximation_reindex {Z : characteristic_locus → Δ} {V V' : characteristic_locus → Γ} (int_109 : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), thi_100 (fun ω => (Z ω, V ω) ∈ A) - thi_100 (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : residue_coordinate_space, prime_power_lift_condition_reindex k Z = Z ∧ thi_100 (fun ω => prime_power_lift_condition_reindex k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI⟩ := int_109.exi_114 (hV.exi_114 hV')
  have hermitian_coordinate_derivation : DependsOn Z (I : Set prime_measure_index) := fun _ _ e => congrArg Prod.fst (hI e)
  have double_variable_polynomial : DependsOn V (I : Set prime_measure_index) := fun _ _ e => congrArg (·.2.1) (hI e)
  have h_loc_20655 : DependsOn V' (I : Set prime_measure_index) := fun _ _ e => congrArg (·.2.2) (hI e)
  obtain ⟨e, A, ke, he⟩ := exists_event_difference_bound (fun x => Z (exists_countable_compatible_extension I x)) (fun x => V' (exists_countable_compatible_extension I x))
    fun x => V (exists_countable_compatible_extension I x)
  obtain ⟨g, hg, act⟩ := exists_admissible_permutation I e
  let k : residue_coordinate_space := ⟨g, I, hg⟩
  have tg : ∀ ω, fin_110 I (g ω) = e (fin_110 I ω) := fun ω => funext (act ω)
  have keep : ∀ ω, Z (g ω) = Z ω := fun ω => by rw [← apply_extension_projection hermitian_coordinate_derivation (g ω), tg, ke, apply_extension_projection hermitian_coordinate_derivation]
  have dep : DependsOn (fun ω => V' ω ≠ V (g ω)) (I : Set prime_measure_index) := fun ω ω' eq => by
    have : fin_110 I ω = fin_110 I ω' := funext fun n => eq n n.2
    show (V' ω ≠ V (g ω)) = (V' ω' ≠ V (g ω'))
    rw [h_loc_20655 eq, ← apply_extension_projection double_variable_polynomial (g ω), ← apply_extension_projection double_variable_polynomial (g ω'), tg, tg, this]
  have dA : ∀ W : characteristic_locus → Γ, DependsOn W (I : Set prime_measure_index) →
      DependsOn (fun ω => (Z ω, W ω) ∈ A) (I : Set prime_measure_index) :=
    fun W det_scaled_evaluation_matrix _ _ e => congrArg (· ∈ A) (Prod.ext (hermitian_coordinate_derivation e) (det_scaled_evaluation_matrix e))
  refine ⟨k, funext fun ω => by simpa [k] using (keep (g.symm ω)).symm, ?_⟩
  have eq : (fun ω => prime_power_lift_condition_reindex k V' ω ≠ V ω) = prime_power_lift_condition_reindex k fun ω => V' ω ≠ V (g ω) :=
    funext fun ω => by simp [k]
  refine le_trans (le_of_eq ?_) (h A)
  rw [eq, frame_matrix_reindex_eq k ⟨I, dep⟩, event_weight_eq_finite_weight dep, event_weight_eq_finite_weight (dA V double_variable_polynomial), event_weight_eq_finite_weight (dA V' h_loc_20655), finite_event_weight,
    finite_event_weight, finite_event_weight, ← he]
  exact congrArg complex_function_condition_2.thi_100 (funext fun x => by rw [← apply_extension_projection double_variable_polynomial (g _), tg, projection_extension])
theorem exists_exceptional_set_of_average_bound [Fintype Γ] [Nonempty Γ] {Z : characteristic_locus → Δ} {V : characteristic_locus → Γ} (int_109 : Loc Z) (hV : Loc V)
    {τ : ℝ} (h : ∀ A : Set (Δ × Γ),
      thi_100 (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, thi_100 fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : characteristic_locus → Γ, siegel_uniformization_1 E ∧ Indep E Z ∧ thi_100 (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E₀, u₀, i₀⟩ := exists_independent_subset_rank_bound Γ int_109
  obtain ⟨k, hk, hτ⟩ := exists_residue_approximation_reindex int_109 hV u₀.1 (V' := E₀) (τ := τ) fun A => by
    rw [expectation_eq_average_constant u₀ i₀ fun z c => (z, c) ∈ A]; linarith [h A]
  exact ⟨prime_power_lift_condition_reindex k E₀, u₀.prime_power_lift_condition_reindex k, hk ▸ i₀.prime_power_lift_condition_reindex k, hτ⟩
theorem exists_independent_coupling [Fintype Γ] [Nonempty Γ] {L L' : characteristic_locus → Δ} {V E : characteristic_locus → Γ} (hL : Loc L)
    (hV : Loc V) (hE : siegel_uniformization_1 E) (hi : Indep E L') : ∃ E' : characteristic_locus → Γ, siegel_uniformization_1 E' ∧ Indep E' L ∧
      thi_100 (fun ω => E' ω ≠ V ω) ≤ thi_100 (fun ω => E ω ≠ V ω) + 2 * thi_100 fun ω => L ω ≠ L' ω := by
  refine exists_exceptional_set_of_average_bound hL hV fun A => ?_
  have h₁ := event_probability_le_of_disagreement (fun ω => (L ω, V ω)) (fun ω => (L' ω, E ω)) (· ∈ A)
  have h₂ := measure_le_add_of_cover (A := fun ω => (L ω, V ω) ≠ (L' ω, E ω)) (B := fun ω => L ω ≠ L' ω)
    (C := fun ω => E ω ≠ V ω) fun ω h₁ h₂ h => h (by rw [not_not.1 h₁, not_not.1 h₂])
  have h₃ : thi_100 (fun ω => (L' ω, E ω) ∈ A) ≤
      (𝔼 c : Γ, thi_100 fun ω => (L ω, c) ∈ A) + thi_100 fun ω => L ω ≠ L' ω := by
    rw [expectation_eq_average_constant hE hi fun z c => (z, c) ∈ A, ← Fintype.expect_const (ι := Γ)
      (thi_100 fun ω => L ω ≠ L' ω), ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun c _ => (event_probability_le_of_disagreement L' L fun z => (z, c) ∈ A).trans_eq
      (by rw [frame_matrix_congr (A := fun ω => L' ω ≠ L ω) (B := fun ω => L ω ≠ L' ω) fun _ => ne_comm])
  linarith
theorem exists_disjoint_independent_frame [Fintype Γ] {Z : characteristic_locus → Δ} {V E₀ : characteristic_locus → Γ} (hV : Loc V) (h₀ : siegel_uniformization_1 E₀)
    (hi : Indep E₀ Z) (I : Finset prime_measure_index) :
    ∃ (E : characteristic_locus → Γ) (U : Finset prime_measure_index), Disjoint I U ∧ siegel_uniformization_1 E ∧ Indep E Z ∧
      thi_100 (fun ω => E ω ≠ V ω) ≤ thi_100 (fun ω => E₀ ω ≠ V ω) ∧ observable_relation E (exi_114 (exi_114 Z V) (fin_110 U)) := by
  have hP : Loc (exi_114 Z V) := hi.2.1.exi_114 hV
  obtain ⟨K, hK⟩ := id hP
  have cond : characteristic_locus_compatibility_1 (exi_114 Z V) E₀ (exi_114 Z V) := ⟨hP, h₀.1, hP, fun c z e => by
    by_cases hce : c = e
    · subst hce; rw [mul_comm]; congr 1 <;> exact frame_matrix_congr fun _ => by tauto
    · rw [measure_eq_zero_of_forall_not_1 (A := fun ω => exi_114 Z V ω = c ∧ E₀ ω = z ∧ exi_114 Z V ω = e)
        fun ω h => hce (h.1.symm.trans h.2.2), zero_mul,
        measure_eq_zero_of_forall_not_1 (A := fun ω => exi_114 Z V ω = c ∧ exi_114 Z V ω = e)
          fun ω h => hce (h.1.symm.trans h.2), zero_mul]⟩
  obtain ⟨g, U, hd, hg, hf⟩ := cond.exists_disjoint_reindexing (random_variable_relation_refl _)
    (hK.mono (Finset.coe_subset.2 (Finset.subset_union_left (s₂ := I))))
  have h_lt_599 : prime_power_lift_condition_reindex g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have hgV : prime_power_lift_condition_reindex g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨prime_power_lift_condition_reindex g E₀, U, Finset.disjoint_of_subset_left Finset.subset_union_right hd, h₀.prime_power_lift_condition_reindex g,
    h_lt_599 ▸ hi.prime_power_lift_condition_reindex g, le_of_eq ?_, hf⟩
  conv_lhs => rw [← hgV]
  exact frame_matrix_reindex_eq g (loc_map_two h₀.1 hV (· ≠ ·))

end Ari_102.PrimeLocalAnalysis.ResidueSums
