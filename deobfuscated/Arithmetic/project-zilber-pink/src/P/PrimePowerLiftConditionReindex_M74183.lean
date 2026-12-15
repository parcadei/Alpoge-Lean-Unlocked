module

public import P.ExistsUniformTraceBound_M17797

@[expose] public section

open MeasureTheory

namespace Ari_102.PrimeLocalAnalysis

variable {Γ Δ Θ : Type}

theorem finite_projection_uniformization (I : Finset prime_measure_index) : siegel_uniformization_1 (fin_110 I) := ⟨FiniteMeasureModels.loc_finite_coordinate_projection I, fun c => by
  rw [← FiniteMeasureModels.configuration_singleton_measure I c, MeasureTheory.map_measureReal_apply
    (FiniteMeasureModels.measurable_finite_coordinate_projection I) (measurableSet_singleton c)]; rfl⟩

theorem siegel_uniformization_1.prime_power_lift_condition_reindex [Fintype Γ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (g : residue_coordinate_space) : siegel_uniformization_1 (prime_power_lift_condition_reindex g E) :=
  ⟨Loc.prime_power_lift_condition_reindex h.1 g, fun c => h.2 c ▸ frame_matrix_reindex_eq g (Loc.comp h.1 (· = c))⟩

theorem siegel_uniformization_1.comp [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) {f : Γ → Δ} (hf : padic_coefficient_condition f) :
    siegel_uniformization_1 (f ∘ E) := by
  classical
  refine ⟨Loc.comp h.1 f, fun c => ?_⟩
  have hc : (Nat.card {a // f a = c} : ℝ) * Fintype.card Δ = Fintype.card Γ := mod_cast hf c
  have : Nonempty Γ := ⟨E (Classical.arbitrary characteristic_locus)⟩; have : Nonempty Δ := ⟨c⟩
  rw [Function.comp_def, FiniteMeasureModels.frame_predicate_rename h.1 (f · = c) (s := .univ) (by simp)]
  simp [h.2, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc ⊢
  field_simp; linarith

theorem uniform_fibers_of_equiv [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : padic_coefficient_condition e := fun c => by
  simp [Nat.card_eq_fintype_card, Fintype.card_congr e, ← e.eq_symm_apply]

theorem prime_condition_of_surjective [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : padic_coefficient_condition f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := .univ) (t := .univ) (by simp),
    Finset.sum_congr rfl fun d _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf d) (hf c)]
  simp [mul_comm]

namespace FiniteMeasureModels

theorem siegel_uniformization_comp_equiv [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (e : Γ ≃ Δ) :
    siegel_uniformization_1 fun ω => e (E ω) := siegel_uniformization_1.comp h (uniform_fibers_of_equiv e)

theorem independent_expectation_mul {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    thi_100 (fun ω => P (Z ω) ∧ Q (Z' ω)) = thi_100 (fun ω => P (Z ω)) * thi_100 fun ω => Q (Z' ω) := by
  classical
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := And.intro (analytic_interpolation_of_height_bound h.1) (analytic_interpolation_of_height_bound h.2.1)
  change (thi_100 fun ω => P (exi_114 Z Z' ω).1 ∧ Q (exi_114 Z Z' ω).2) = _
  rw [frame_predicate_rename (Loc.exi_114 h.1 h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t)
    (fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩), frame_predicate_rename h.1 P hs, frame_predicate_rename h.2.1 Q ht,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr (by ext; simp [and_and_and_comm]) fun x _ => ?_
  rw [← h.2.2]; exact frame_matrix_congr fun ω => Prod.ext_iff

theorem random_variable_relation_refl (Z : characteristic_locus → Γ) : observable_relation Z Z := fun _ _ h => h

theorem observable_relation_prime_power_zero_one (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z (exi_114 Z Z') :=
  fun _ _ h => congrArg Prod.fst h

theorem coordinate_pair_relation (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z' (exi_114 Z Z') :=
  fun _ _ h => congrArg Prod.snd h

theorem siegel_uniformization_fst_of_prod_1 [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E E')) :
    siegel_uniformization_1 E := siegel_uniformization_1.comp h (f := Prod.fst) fun c => by
  rw [Nat.card_congr (⟨fun a => a.1.2, fun d => ⟨(c, d), rfl⟩, by rintro ⟨⟨_, _⟩, rfl⟩; rfl,
    fun _ => rfl⟩ : {a : Γ × Δ // a.1 = c} ≃ Δ), Nat.card_eq_fintype_card, Fintype.card_prod,
    mul_comm]

theorem uniformization_right [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E E')) :
    siegel_uniformization_1 E' := siegel_uniformization_fst_of_prod_1 (E' := E) (siegel_uniformization_comp_equiv h (Equiv.prodComm Γ Δ))

end FiniteMeasureModels

theorem uniform_pair_iff [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} :
    siegel_uniformization_1 (exi_114 E E') ↔ siegel_uniformization_1 E ∧ siegel_uniformization_1 E' ∧ Indep E E' := by
  have hcard : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  have h_ne_zero_20 (c : Γ) (z : Δ) : (thi_100 fun ω => exi_114 E E' ω = (c, z)) =
      thi_100 fun ω => E ω = c ∧ E' ω = z := FiniteMeasureModels.frame_matrix_congr fun _ => Prod.ext_iff
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, _, _, hind⟩ => ⟨Loc.exi_114 h₁.1 h₂.1, fun a => ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := And.intro (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h) (FiniteMeasureModels.uniformization_right h)
    exact ⟨h₁, h₂, h₁.1, h₂.1, fun c z => by rw [← h_ne_zero_20, h.2 (c, z), h₁.2 c, h₂.2 z, hcard]⟩
  · rw [h_ne_zero_20, hind a.1 a.2, h₁.2, h₂.2, hcard]

theorem joint_iff_marginals_and_independence {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, characteristic_locus → Γ α} : siegel_uniformization_1 (fun ω α => E α ω) ↔ (∀ α, siegel_uniformization_1 (E α)) ∧ joint_observable_condition E := by
  have h_ne_zero_20 (c : (α : σ) → Γ α) : (thi_100 fun ω => (fun α => E α ω) = c) =
      thi_100 fun ω => ∀ α, E α ω = c α := FiniteMeasureModels.frame_matrix_congr fun _ => funext_iff
  have hcard : (1 : ℝ) / Fintype.card ((α : σ) → Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by
    rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  refine ⟨fun h => ?_, fun ⟨hE, _, hind⟩ => ⟨Loc.wei_100 fun α => (hE α).1, fun c => ?_⟩⟩
  · have hE : ∀ α, siegel_uniformization_1 (E α) := fun α =>
      FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun ω (j : {j // j ≠ α}) => E j ω)
        (FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.piSplitAt α Γ))
    refine ⟨hE, fun α => (hE α).1, fun c => ?_⟩
    rw [← h_ne_zero_20, h.2 c, hcard]
    exact Finset.prod_congr rfl fun α _ => ((hE α).2 (c α)).symm
  · rw [h_ne_zero_20, hind c, hcard]
    exact Finset.prod_congr rfl fun α _ => (hE α).2 (c α)

theorem Indep.symm {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [FiniteMeasureModels.frame_matrix_congr fun _ => and_comm, h.2.2 c z, mul_comm]⟩

theorem Indep.prime_power_lift_condition_reindex {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') (g : residue_coordinate_space) :
    Indep (prime_power_lift_condition_reindex g Z) (prime_power_lift_condition_reindex g Z') :=
  ⟨Loc.prime_power_lift_condition_reindex h.1 g, Loc.prime_power_lift_condition_reindex h.2.1 g, fun c z => (frame_matrix_reindex_eq g (Loc.comp (Loc.exi_114 h.1 h.2.1) fun a =>
    a.1 = c ∧ a.2 = z)).trans ((h.2.2 c z).trans (congrArg₂ (· * ·)
      (frame_matrix_reindex_eq g (Loc.comp h.1 (· = c))).symm (frame_matrix_reindex_eq g (Loc.comp h.2.1 (· = z))).symm))⟩

theorem Indep.mono {Γ' Δ' : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {Y : characteristic_locus → Γ'} {Y' : characteristic_locus → Δ'}
    (h : Indep Z Z') (hY : observable_relation Y Z) (hY' : observable_relation Y' Z') : Indep Y Y' := by
  refine ⟨Loc.smooth_curve_pair_function h.1 hY, Loc.smooth_curve_pair_function h.2.1 hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := FiniteMeasureModels.exists_predicate_of_observable (A := (Y · = c)) fun ω ω' hω =>
    congrArg (· = c) (hY ω ω' hω)
  obtain ⟨Q, hQ⟩ := FiniteMeasureModels.exists_predicate_of_observable (A := (Y' · = z)) fun ω ω' hω =>
    congrArg (· = z) (hY' ω ω' hω)
  rw [hP, hQ, ← FiniteMeasureModels.independent_expectation_mul h P Q]
  exact FiniteMeasureModels.frame_matrix_congr fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem indep_of_disjoint_supports {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {I I' : Finset prime_measure_index}
    (h : DependsOn Z (I : Set prime_measure_index)) (h' : DependsOn Z' (I' : Set prime_measure_index)) (hd : Disjoint I I') :
    Indep Z Z' := ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => FiniteMeasureModels.independent_intersection_product
    (FiniteMeasureModels.depends_on_of_observable h (FiniteMeasureModels.observable_relation_comp_1 Z (· = c)))
    (FiniteMeasureModels.depends_on_of_observable h' (FiniteMeasureModels.observable_relation_comp_1 Z' (· = z))) hd⟩

theorem Indep.indep_pair_reassoc {Z₁ : characteristic_locus → Γ} {Z₂ : characteristic_locus → Δ} {Z₃ : characteristic_locus → Θ} (h : Indep Z₁ (exi_114 Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep (exi_114 Z₁ Z₂) Z₃ ∧ Indep Z₂ (exi_114 Z₁ Z₃) := by
  have e₁ := fun a b c => h.2.2 a (b, c)
  have e₂ := (Indep.mono h (FiniteMeasureModels.random_variable_relation_refl Z₁) (FiniteMeasureModels.observable_relation_prime_power_zero_one Z₂ Z₃)).2.2
  have e₃ := (Indep.mono h (FiniteMeasureModels.random_variable_relation_refl Z₁) (FiniteMeasureModels.coordinate_pair_relation Z₂ Z₃)).2.2
  simp only [exi_114, Prod.mk.injEq] at e₁ e₂ e₃
  refine ⟨⟨Loc.exi_114 h.1 h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩,
    ⟨h'.1, Loc.exi_114 h.1 h'.2.1, fun b ⟨a, c⟩ => ?_⟩⟩ <;>
    simp only [exi_114, Prod.mk.injEq]
  · rw [e₂, mul_assoc, ← h'.2.2 b c, ← e₁]; exact FiniteMeasureModels.frame_matrix_congr fun _ => and_assoc
  · rw [e₃, mul_left_comm, ← h'.2.2 b c, ← e₁]
    exact FiniteMeasureModels.frame_matrix_congr fun _ => and_left_comm

theorem Indep.finite_polynomial_system_estimate [Fintype Γ] {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : siegel_uniformization_1 (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have hF : Loc fun ω => e (Z ω) (E ω) := Loc.comp (Loc.exi_114 hE.1 h.2.1) fun p => e p.2 p.1
  have meet : ∀ c z, (thi_100 fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) =
      1 / Fintype.card Γ * thi_100 fun ω => Z ω = z := fun c z => by
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact FiniteMeasureModels.frame_matrix_congr fun ω => and_congr_left fun hz => by
      rw [hz, Equiv.eq_symm_apply]
  obtain ⟨s, hs⟩ := FiniteMeasureModels.analytic_interpolation_of_height_bound h.2.1
  have eventually_norm_sub_fderiv_le_second_variable : ∀ c, (thi_100 fun ω => e (Z ω) (E ω) = c) = 1 / Fintype.card Γ := fun c => by
    rw [← FiniteMeasureModels.sum_fiber_measure_eq (A := fun ω => e (Z ω) (E ω) = c) h.2.1 (Loc.comp hF (· = c))
      fun ω _ => hs ω, Finset.sum_congr rfl fun z _ => (FiniteMeasureModels.frame_matrix_congr fun _ =>
        and_comm).trans (meet c z), ← Finset.mul_sum, FiniteMeasureModels.sum_fiber_measures_eq_one h.2.1 hs, mul_one]
  exact ⟨⟨hF, eventually_norm_sub_fderiv_le_second_variable⟩, hF, h.2.1, fun c z => by rw [meet c z, eventually_norm_sub_fderiv_le_second_variable]⟩

namespace FiniteMeasureModels

private theorem measure_forall_eq_prod {σ : Type} {A : σ → characteristic_locus → Prop} {I : σ → Finset prime_measure_index}
    (h : ∀ α, DependsOn (A α) (I α : Set prime_measure_index)) (hd : Pairwise fun α β => Disjoint (I α) (I β))
    (s : Finset σ) : thi_100 (fun ω => ∀ α ∈ s, A α ω) = ∏ α ∈ s, thi_100 (A α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using probability_eq_one_of_forall (A := fun _ => True) fun _ => trivial
  | insert a s ha ih =>
    have hs : DependsOn (fun ω => ∀ α ∈ s, A α ω) ((s.biUnion I : Finset prime_measure_index) : Set prime_measure_index) :=
      fun x y hxy => propext (forall₂_congr fun α hα => Iff.of_eq ((h α) fun i hi =>
        hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨α, hα, hi⟩))))
    rw [Finset.prod_insert ha, ← ih, ← independent_intersection_product (h a) hs
      ((Finset.disjoint_biUnion_right _ _ _).2 fun b hb => hd fun e => ha (e ▸ hb))]
    exact frame_matrix_congr fun ω => by simp

theorem independent_of_disjoint_dependencies {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α}
    {I : σ → Finset prime_measure_index} (h : ∀ α, DependsOn (Z α) (I α : Set prime_measure_index))
    (hd : Pairwise fun α β => Disjoint (I α) (I β)) : joint_observable_condition Z :=
  ⟨fun α => ⟨I α, h α⟩, fun c => (frame_matrix_congr fun _ => by simp).trans (measure_forall_eq_prod
    (A := fun α ω => Z α ω = c α) (fun α => depends_on_of_observable (h α) (observable_relation_comp_1 (Z α) (· = c α)))
    hd _)⟩

theorem residue_compatible_of_local {Z : characteristic_locus → Γ} (h : Loc Z) (g : residue_coordinate_space) : residue_families_compatible (prime_power_lift_condition_reindex g Z) Z :=
  fun c => frame_matrix_reindex_eq g (Loc.comp h (· = c))

theorem uniformizations_equivalent [Fintype Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E') :
    residue_families_compatible E E' := fun c => (h.2 c).trans (h'.2 c).symm

theorem joint_law_eq_of_uniform_indep {Z Y : characteristic_locus → Γ} {Z' Y' : characteristic_locus → Δ} (h : Indep Z Z') (h' : Indep Y Y')
    (l : residue_families_compatible Z Y) (l' : residue_families_compatible Z' Y') : residue_families_compatible (exi_114 Z Z') (exi_114 Y Y') := fun ⟨a, b⟩ => by
  simp only [exi_114, Prod.mk.injEq]; rw [h.2.2 a b, h'.2.2 a b, l a, l' b]

end FiniteMeasureModels

end Ari_102.PrimeLocalAnalysis
