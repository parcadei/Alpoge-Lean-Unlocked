module

public import P.ExistsBoundAfterMatrixMap_M14708
public import P.ExistsFiniteInfimumWitness_M22381

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.ContinuousMatrixOperators
open int_102 int_102.Sub MonotoneSubspacePair
variable {C R : Type} {r r' : FinitelyGeneratedRelAlgClosedBase C R} (ρ : MonotoneSubspacePair r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem coordinate_le_high (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem mul_lower_le_error (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) :=
  Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem high_option (x : Tag C) (a : ι → Tag C) :
    ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a :=
  eq_of_forall_ge_iff fun z => by simp [MonotoneSubspacePair.high, Option.forall]

theorem low_option_1 (x : Tag R) (b : κ → Tag R) :
    ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b :=
  eq_of_forall_le_iff fun z => by simp [MonotoneSubspacePair.low, Option.forall]

theorem unit_family_action_eq (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [MonotoneSubspacePair.high]
theorem low_const_unit (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [MonotoneSubspacePair.low]

theorem regular_upper_le_sup {u u₀ : C} (h : r.regular_function_pair_condition u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have e := fun v => high_low_pairing ρ (fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨u₀, c⟩) b
  simp only [high_option, unit_family_action_eq] at e
  have hu0 := e u₀
  rw [sup_idem] at hu0
  have h1 := ρ.M.rel_add (A := ρ.U ⟨u, c⟩ ⊔ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right
    (sup_le_sup_right le_sup_right _)
  rw [ρ.M.rel_sup_right_1, ρ.M.rel_sup_right_1] at h1
  have h0 : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) (ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) ≤ 0 := by
    have hf : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ⊤ := by rw [hu0]; exact ENNReal.coe_ne_top
    rw [← ENNReal.add_le_add_iff_right hf, zero_add, ← h1, e, hu0]
    exact_mod_cast h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c
  exact le_sup_left.trans (le_sup_left.trans (ρ.M.strict (le_zero_iff.1 h0)))

theorem inf_high_le_regular_kernel {τ t₀ : R} (h : r.regular_parameter_condition τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have e := fun v => high_low_pairing ρ a fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨t₀, c⟩
  simp only [low_option_1, low_const_unit] at e
  have ht := e t₀
  rw [inf_idem] at ht
  have h1 := rel_inf_eq_add (M := ρ.M.toRelativeSubmoduleMeasure) (ρ.high a) (ρ.K ⟨t₀, c⟩) (ρ.K ⟨τ, c⟩)
  rw [inf_comm (ρ.K ⟨t₀, c⟩)] at h1
  have h0 : ρ.M.rel (ρ.high a ⊓ ρ.K ⟨t₀, c⟩) (ρ.K ⟨τ, c⟩) ≤ 0 := by
    have hf : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ⊤ := by rw [ht]; exact ENNReal.coe_ne_top
    rw [← ENNReal.add_le_add_iff_left hf, add_zero, ← h1, e, ht]
    exact_mod_cast h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c
  exact (inf_comm _ _).trans_le (ρ.M.strict (le_zero_iff.1 h0))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

private theorem exists_derivative_of_vanishing : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧
        ρ.M.rel (t.inf id) G ≤ ε :=
  exists_finite_infimum_witness ρ.M _ (ρ.K k₀) (ρ.U ⟨γ 0, c - 0 * b⟩ ⊔ ρ.K k₀) ⟨0, le_rfl, rfl⟩
    (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)
    (by rw [ρ.M.rel_sup_right_1, eval_relations_eq_zero_iff]; exact ENNReal.coe_ne_top)

theorem is_glb_ray_sup :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.mat_100 k₀ γ c b) := by
  have h := (exists_derivative_of_vanishing ρ k₀ γ c b).imp fun _ h => h.1
  rw [MonotoneSubspacePair.mat_100, dite_eq_left h]
  exact h.choose_spec

theorem path_subspace_le_sup {y : ℝ} (hy : 0 ≤ y) : ρ.mat_100 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (is_glb_ray_sup ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem equivariant_factor_comparison {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) :
    A ≤ ρ.mat_100 k₀ γ c b :=
  (is_glb_ray_sup ρ k₀ γ c b).2 <| by rintro _ ⟨y, hy, rfl⟩; exact h y hy

theorem local_approximation_error_le {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.mat_100 k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, ht⟩ := exists_derivative_of_vanishing ρ k₀ γ c b
  obtain ⟨t, polynomial_criterion_of_level_bounds, hle⟩ := ht ε hε
  rw [hG.unique (is_glb_ray_sup ρ k₀ γ c b)] at hle
  simp only [Set.subset_def, mem_coe, Set.mem_ofPred_eq] at polynomial_criterion_of_level_bounds
  choose! f eq_zero_of_rat_mul_integral hf using polynomial_criterion_of_level_bounds
  refine ⟨t.image f, by simpa using eq_zero_of_rat_mul_integral,
    (ρ.M.rel_monotone_left (Finset.le_inf fun A hA => ?_) _).trans hle⟩
  rw [id, hf A hA]
  exact Finset.inf_le (mem_image_of_mem f hA)

theorem local_mean_square_mono {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.mat_100 k₀ γ c b ≤ ρ.mat_100 k₀ γ c' b' :=
  equivariant_factor_comparison ρ k₀ γ c' b' fun y hy => (path_subspace_le_sup ρ k₀ γ c b hy).trans <|
    sup_le_sup_right (ρ.representation_identity (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, by nlinarith⟩)) _

theorem join_distance_eq_exp_error (h : r.MatrixNormScaling) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) =
      ENNReal.ofReal ((Real.exp δ - 1) * r.tendsto_of_flat_valuation_transfer k₀ x) := by
  have hx : ρ.U x ≤ ρ.U (x.up δ) := ρ.representation_identity ⟨rfl, le_add_of_nonneg_right hδ⟩
  have hn : (r.N (fun _ : Unit => k₀) (fun _ => x.up δ) 1 : ℝ) = Real.exp δ * r.tendsto_of_flat_valuation_transfer k₀ x :=
    h.col _ (fun _ => x) 1 δ
  have e := ρ.M.rel_add (A := ρ.U (x.up δ) ⊔ ρ.K k₀) le_sup_right (sup_le_sup_right hx _)
  rw [ρ.M.rel_sup_right_1, ρ.M.rel_sup_right_1, eval_relations_eq_zero_iff, eval_relations_eq_zero_iff] at e
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top e.symm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), hn, FilteredMatrixGauge.tendsto_of_flat_valuation_transfer]
  ring_nf

theorem is_glb_of_matrix_norm_scaling (h : r.MatrixNormScaling) :
    IsGLB {A | ∃ b' < b, A = ρ.mat_100 k₀ γ c b'} (ρ.mat_100 k₀ γ c b) := by
  refine ⟨by rintro _ ⟨b', hb', rfl⟩; exact local_mean_square_mono ρ k₀ γ le_rfl hb'.le,
    fun G hG => equivariant_factor_comparison ρ k₀ γ c b fun y hy => ρ.M.strict (le_zero_iff.1 ?_)⟩
  have ht : Tendsto (fun η : ℝ =>
      ENNReal.ofReal ((Real.exp (y * η) - 1) * r.tendsto_of_flat_valuation_transfer k₀ ⟨γ y, c - y * b⟩)) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using ((by fun_prop : Continuous fun η : ℝ =>
      (Real.exp (y * η) - 1) * r.tendsto_of_flat_valuation_transfer k₀ ⟨γ y, c - y * b⟩)).tendsto 0
  refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) => ?_)
  rw [← join_distance_eq_exp_error ρ k₀ h _ (mul_nonneg hy hη.le)]
  have e : (⟨γ y, c - y * (b - η)⟩ : Tag C) = Tag.up (y * η) ⟨γ y, c - y * b⟩ :=
    Tag.ext rfl (by simp only [Tag.up]; ring)
  exact ρ.M.rel_monotone_left (e ▸ (hG ⟨b - η, by linarith, rfl⟩).trans (path_subspace_le_sup ρ k₀ γ c _ hy)) _

variable (ρ' : MonotoneSubspacePair r')

theorem correspondence_sup_kernel (x : Tag C) :
    SubspaceCorrespondence ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  simpa [test_columns_one_eq_sup, complementary_minor_eq_top_of_empty, pow_unit_1, low_const_unit] using SubspaceCorrespondence.basic (ρ := ρ) (ρ' := ρ')
    (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → Tag R)
    (Matrix.of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) 0 (1 : Matrix Unit Unit ℚ)

theorem inf_join_distance_bound {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) :
    SubspaceCorrespondence ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton a => simpa using correspondence_sup_kernel ρ k₀ ρ' (x a)
  | cons a s _ _ ih => simpa using (correspondence_sup_kernel ρ k₀ ρ' (x a)).inf ih

private theorem local_mean_square_subset_bound {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.mat_100 k₀ γ c b) ≤ ε n)
    (h_loc_1991 : ∀ n, Y n ⊆ Z n) (int_109 : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.mat_100 k₀ γ c b) +
      ρ.M.rel (ρ.mat_100 k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le)
    fun n => ?_
  rw [ρ.M.ree_100 (Finset.le_inf fun y hy => path_subspace_le_sup ρ k₀ γ c b (int_109 n y hy)), add_zero]
  exact (ρ.M.rel_monotone_left (Finset.inf_mono (h_loc_1991 n)) _).trans (hY n)

theorem local_scale_comparison : SubspaceCorrespondence ρ ρ' (fun _ : Unit => k₀) Unit (ρ.mat_100 k₀ γ c b) (ρ'.mat_100 k₀ γ c b) := by
  have hn (n : ℕ) : 0 < ((n : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y h_mem_1528 hY using fun n => local_approximation_error_le ρ k₀ γ c b (hn n)
  choose Y' h_loc_14971 hY' using fun n => local_approximation_error_le ρ' k₀ γ c b (hn n)
  have int_109 (n : ℕ) : ∀ y ∈ insert 0 (Y n ∪ Y' n), 0 ≤ y := by
    simp only [mem_insert, mem_union]
    rintro y (rfl | hy | hy); exacts [le_rfl, h_mem_1528 n y hy, h_loc_14971 n y hy]
  exact SubspaceCorrespondence.lim (fun n => inf_join_distance_bound ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) _)
    (local_mean_square_subset_bound ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY
      (fun _ => subset_union_left.trans (subset_insert _ _)) int_109)
    (local_mean_square_subset_bound ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY'
      (fun _ => subset_union_right.trans (subset_insert _ _)) int_109)
end cut

end Ari_102.FiniteConfigurations.ContinuousMatrixOperators
