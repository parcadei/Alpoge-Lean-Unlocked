module

public import P.EvalEqHalfSupportIntegral_M03774
public import P.EqOfAgreeOnFinset_M59895
import P.BasedComparisonOfEqualWeights_M57553

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteFamilies_4
open FiniteVariableFamily FiniteNorm
open Flat (half_support_integral)

theorem pretransitive_permutation_family {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat)
    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I] [MulAction.IsPretransitive Γ I]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ} (hw : ∀ v g x, wt v (ρ v g x) = wt v x)
    (S : Finset V) (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → double_block_equiv) (q : V) :
    (canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size T wt + ((half_support_integral fun v : (insert q S : Finset V) => y v) - half_support_integral fun v : S => y v) *
      Real.log (Fintype.card I) ≤ (canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size (marked_coordinate_weight {u} q c T) fun v a => wt v a.1 := by
  have bounded_field_representation_one {Y : V → Type} {J : Type} (R : (∀ v, Y v) → ℚ) (d : ∀ v, Y v → J) :
      ∀ x, R x ≠ 0 → ∀ v ∈ ({u} : Finset V), ∀ v' ∈ ({u} : Finset V), d v (x v) = d v' (x v') := by
    intro x _ v wed_100 v' hv'
    rw [mem_singleton.1 wed_100, mem_singleton.1 hv']
  rw [← le_sub_iff_add_le]
  refine BoundedTensorFunctional.weighted_fiber_support_transfer _ h0 _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a, wt v a * τ v a
  have hres : BasedComparisonFamily (weighted_sum_on_count_fibre (fun _ a => a) T n τ) (mat_100 T wt n b) := by
    refine based_comparison_of_support (fun v a => has_multiplicities a (τ v)) (fun _ a => a) (fun z hz => ?_) fun z hz => (multiplicities_and_nonvanishing hz).1
    rw [abs_eq_of_prime_dvd, ite_eq_left hz, mat_100, ite_eq_left fun v => (hz v).trace_dual_embedding_orthogonality (wt v)]
  have h_loc_11894 := hres.local_factor_congruence hτ
  have : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) := ⟨fun ω ω' =>
    ⟨fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose,
      funext fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose_spec⟩⟩
  let ρ' (v : V) : (Fin n → Γ) →* Equiv.Perm (Fin n → X v) :=
    MonoidHom.mk' (fun g => Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext x i; simp
  let c' (v : V) (a : Fin n → X v) (i : Fin n) : I := c v (a i)
  have h1 := invariant_nonzero_tensor F ρ' (mat_100 T wt n b) h_loc_11894 (fun g x => by simp [mat_100, exists_uniform_valuation_bound_of_is_algebraic, ρ', hT, hw]) S
    (fun v wed_100 x a => ?_) hu c' (fun g x => funext fun i => hc (g i) (x i)) y q
  · have h2 := (canonical_tensor_functional F.toMonotoneTensorFunctional y).tensor_weight_of_restriction ((based_comparison_of_equal_weights (singleton_nonempty u) (bounded_field_representation_one T c) q).local_factor_congruence h0)
      (fun v a => wt v a.1)
      ((based_comparison_of_equal_weights (c := c') (singleton_nonempty u) (bounded_field_representation_one _ c') q).local_factor_congruence h_loc_11894)
      (fun v a => ∑ i, wt v (a.1 i) = b v) (fun _ a i => (a.1 i, a.2 i))
      (fun z hz => by
        rw [tensor_power_configuration]
        simp only [marked_coordinate_weight, mat_100, hz, implies_true, ite_true, c'])
      (fun z hz => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1) (w := ∑ v, b v)
      fun z hz => (sum_congr rfl fun v _ => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1 v).ge
    have h3 := F.exists_residue_specialization hres y
    have h4 : weighted_degree_sum wt τ = ∑ v, b v := rfl
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
    simp only [section_value_1] at h2 ⊢
    linarith
  · have hwt (v' : V) : ∑ i, wt v' (Function.update x v a v' i) = ∑ i, wt v' (x v' i) := by
      by_cases h : v' = v
      · subst h
        simp only [hS' v' wed_100]
      · rw [Function.update_of_ne h]
    have hlo_148 (i : Fin n) : T (fun v' => Function.update x v a v' i) = T fun v' => x v' i := by
      rw [← hS v wed_100 (fun v' => x v' i) (a i)]
      exact congrArg T (funext fun v' => Function.apply_update (fun v' (w : Fin n → X v') => w i) x v a v')
    simp only [mat_100, exists_uniform_valuation_bound_of_is_algebraic, hwt, hlo_148]

variable (F : Flat) (a : FiniteVariableFamily) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (c : a.X v₀ → M)
  (q : Q → double_block_equiv)

open Classical in
def finite_configuration_weight (D : Finset Q) (z : ∀ v, (a.variable_condition_extend v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def lift_vertex_finset (S : Finset a.V) (D : Finset Q) : Finset (a.variable_condition_extend v₀ c q).V := S.disjSum D

theorem extended_family_value (z : ∀ v, (a.variable_condition_extend v₀ c q).X v) : (a.variable_condition_extend v₀ c q).norm_sum_le_homogeneous_card z = a.norm_sum_le_homogeneous_card fun v => z (.inl v) := by
  have : (a.variable_condition_extend v₀ c q).norm_sum_le_homogeneous_card z = ∑ v : a.V ⊕ Q, (a.variable_condition_extend v₀ c q).wt v (z v) + a.wei_121 := rfl
  rw [this, Fintype.sum_sum_type]
  exact congrArg (· + a.wei_121) ((congrArg _ sum_const_zero).trans (add_zero _))

theorem configuration_weight_univ : finite_configuration_weight a v₀ c q univ = (a.variable_condition_extend v₀ c q).T := by
  classical
  funext z
  exact if_congr ⟨fun h p => h p (mem_univ p), fun h p _ => h p⟩ rfl rfl

open Classical in
theorem configuration_weight_insert (D : Finset Q) (p : Q) (z : ∀ v, (a.variable_condition_extend v₀ c q).X v) : finite_configuration_weight a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then finite_configuration_weight a v₀ c q D z else 0 :=
  (if_congr (forall_mem_insert ..) rfl rfl).trans (ite_and ..)

theorem lift_vertex_finset_insert (S : Finset a.V) (D : Finset Q) (p : Q) :
    lift_vertex_finset a v₀ c q S (insert p D) = insert (.inr p) (lift_vertex_finset a v₀ c q S D) := by
  ext (v | v)
  · exact inl_mem_disjSum.trans ⟨fun h => mem_insert_of_mem (inl_mem_disjSum.2 h),
      fun h => (mem_insert.1 h).elim (fun h => nomatch h) inl_mem_disjSum.1⟩
  · exact inr_mem_disjSum.trans (mem_insert.trans <| Iff.symm <| mem_insert.trans <|
      or_congr Sum.inr_injective.eq_iff inr_mem_disjSum)

theorem half_support_integral_lift_empty (S : Finset a.V) :
    (half_support_integral fun v : lift_vertex_finset a v₀ c q S ∅ => (a.variable_condition_extend v₀ c q).y v) = half_support_integral fun v : S => a.y v := by
  refine half_support_integral_eq_of_range _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, wed_100⟩, rfl⟩
    · exact ⟨⟨v, inl_mem_disjSum.1 wed_100⟩, rfl⟩
    · exact absurd (inr_mem_disjSum.1 wed_100) (notMem_empty v)
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩

theorem half_support_integral_lift_univ (S : Finset a.V) :
    (half_support_integral fun v : lift_vertex_finset a v₀ c q S univ => (a.variable_condition_extend v₀ c q).y v) = half_support_integral (Sum.elim (fun v : S => a.y v) q) := by
  refine half_support_integral_eq_of_range _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, wed_100⟩, rfl⟩
    · exact ⟨.inl ⟨v, inl_mem_disjSum.1 wed_100⟩, rfl⟩
    · exact ⟨.inr v, rfl⟩
  · rintro _ ⟨v | v, rfl⟩
    · exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩
    · exact ⟨⟨.inr v, inr_mem_disjSum.2 (mem_univ v)⟩, rfl⟩

theorem siegel_step_restrict_extend (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.SiegelGeneratorStep ((a.variable_condition_extend v₀ c q).restrict_ultrascale (finite_configuration_weight a v₀ c q D)) := by
  classical
  refine SiegelGeneratorStep.common_placement_uniqueness ⟨a.V ⊕ Q, Sum.elim a.y q, .inl, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x x' => x' (.inl v) = x v) fun p _ x' => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp, ?_⟩
    (fun x x' hx' hA => ?_) (fun x x₁ x₂ h₁ h₂ hA₁ hA₂ => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg (fun m : M => ∀ hp : p ∉ D, m = m₀ p hp) (h' _ rfl)
  · obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(ite_eq_left (ite_ne_right_iff.1 hx').1).symm, (extended_family_value a v₀ c q x').ge⟩
  · funext o
    rcases o with v | p
    · exact (hA₁ (.inl v)).trans (hA₂ (.inl v)).symm
    · by_cases hp : p ∈ D
      · exact ((ite_ne_right_iff.1 h₁).1 p hp).trans <| Eq.trans
          (congrArg c ((hA₁ (.inl v₀)).trans (hA₂ (.inl v₀)).symm)) ((ite_ne_right_iff.1 h₂).1 p hp).symm
      · exact (hA₁ (.inr p) hp).trans (hA₂ (.inr p) hp).symm
  · refine ⟨Sum.rec x fun p => if hp : p ∈ D then c (x v₀) else m₀ p hp,
      ite_ne_right_iff.2 ⟨fun p hp => dite_eq_left hp, hx⟩, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact fun hp => dite_eq_right hp

theorem finite_configuration_weight_ne_zero (h0 : a.T ≠ 0) (D : Finset Q) : finite_configuration_weight a v₀ c q D ≠ 0 :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  SiegelGeneratorStep.local_factor_congruence (siegel_step_restrict_extend a v₀ c q D fun _ _ => c (x v₀)) h0

theorem siegel_generator_step_extend : a.SiegelGeneratorStep (a.variable_condition_extend v₀ c q) := by
  have := siegel_step_restrict_extend a v₀ c q univ fun p hp => absurd (mem_univ p) hp
  rwa [configuration_weight_univ] at this

theorem siegel_generator_step_of_restriction : ((a.variable_condition_extend v₀ c q).restrict_ultrascale (finite_configuration_weight a v₀ c q ∅)).SiegelGeneratorStep a :=
  SiegelGeneratorStep.comparison_of_reindex_on_support (a := (a.variable_condition_extend v₀ c q).restrict_ultrascale (finite_configuration_weight a v₀ c q ∅)) Sum.inl (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun _ _ => ite_eq_left (by simp)) (fun _ _ _ => trivial) fun z _ => (extended_family_value a v₀ c q z).le

def finite_set_mass (D : Finset Q) : ℝ := ((a.variable_condition_extend v₀ c q).restrict_ultrascale (finite_configuration_weight a v₀ c q D)).is_analytic_over_of_involution_preserving F

theorem linear_forms_lift_empty (h0 : a.T ≠ 0) : finite_set_mass F a v₀ c q ∅ = a.is_analytic_over_of_involution_preserving F :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  le_antisymm (SiegelGeneratorStep.linear_forms_le_twice_bound F (siegel_generator_step_of_restriction a v₀ c q) (finite_configuration_weight_ne_zero a v₀ c q h0 ∅))
    (SiegelGeneratorStep.linear_forms_le_twice_bound F (siegel_step_restrict_extend a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem linear_forms_lift_univ : finite_set_mass F a v₀ c q univ = (a.variable_condition_extend v₀ c q).is_analytic_over_of_involution_preserving F := by
  rw [finite_set_mass, configuration_weight_univ]
  rfl

variable (c : ∀ v, a.X v → M)

def int_100 : ∀ v, (a.variable_condition_extend v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem lift_cost_insert_le (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) : finite_set_mass F a v₀ (c v₀) q (insert p D) ≤ finite_set_mass F a v₀ (c v₀) q D +
      ((half_support_integral fun v : lift_vertex_finset a v₀ (c v₀) q S (insert p D) => (a.variable_condition_extend v₀ (c v₀) q).y v) -
        half_support_integral fun v : lift_vertex_finset a v₀ (c v₀) q S D => (a.variable_condition_extend v₀ (c v₀) q).y v) * Real.log (Fintype.card M) := by
  classical
  have hv₀ : Sum.inl v₀ ∈ lift_vertex_finset a v₀ (c v₀) q S D := inl_mem_disjSum.2 h₀
  have outside_exceptional_primes (z) (hz : finite_configuration_weight a v₀ (c v₀) q D z ≠ 0) :
      ∀ u ∈ lift_vertex_finset a v₀ (c v₀) q S D, int_100 a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro (u | u) hu
    · exact hc _ (ite_ne_right_iff.1 hz).2 u (inl_mem_disjSum.1 hu) v₀ h₀
    · exact (ite_ne_right_iff.1 hz).1 u (inr_mem_disjSum.1 hu)
  have h1 := marked_tensor_size_le F.toMonotoneTensorFunctional (finite_configuration_weight_ne_zero a v₀ (c v₀) q h0 D) (a.variable_condition_extend v₀ (c v₀) q).y (a.variable_condition_extend v₀ (c v₀) q).wt
    _ ⟨_, hv₀⟩ (int_100 a v₀ q c) (fun z hz u hu v wed_100 => (outside_exceptional_primes z hz u hu).trans (outside_exceptional_primes z hz v wed_100).symm) (.inr p)
  have h2 := (canonical_tensor_functional F.toMonotoneTensorFunctional (a.variable_condition_extend v₀ (c v₀) q).y).weighted_tensor_size_le_of_pullback
    (T := marked_coordinate_weight (lift_vertex_finset a v₀ (c v₀) q S D) (.inr p) (int_100 a v₀ q c) (finite_configuration_weight a v₀ (c v₀) q D))
    (fun v x => (x, int_100 a v₀ q c v x)) (fun z => ?_) (finite_configuration_weight_ne_zero a v₀ (c v₀) q h0 (insert p D))
    (ws := (a.variable_condition_extend v₀ (c v₀) q).wt) (wt := fun v x => (a.variable_condition_extend v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  · rw [eval_eq_half_support_integral, eval_eq_half_support_integral, ← lift_vertex_finset_insert] at h1
    exact (add_le_add_left (h2.trans h1) a.wei_121).trans_eq (add_right_comm ..)
  · rw [configuration_weight_insert]
    by_cases hz : finite_configuration_weight a v₀ (c v₀) q D z = 0
    · simp only [marked_coordinate_weight, hz, ite_self]
    · exact if_congr ⟨fun h u hu => (outside_exceptional_primes z hz u hu).trans h.symm, fun h => (h _ hv₀).symm⟩ rfl rfl

theorem support_integral_difference_bound (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.variable_condition_extend v₀ (c v₀) q).is_analytic_over_of_involution_preserving F ≤ a.is_analytic_over_of_involution_preserving F +
      (half_support_integral (Sum.elim (fun v : S => a.y v) q) - half_support_integral fun v : S => a.y v) * Real.log (Fintype.card M) := by
  have key (D : Finset Q) : finite_set_mass F a v₀ (c v₀) q D ≤ a.is_analytic_over_of_involution_preserving F +
      ((half_support_integral fun v : lift_vertex_finset a v₀ (c v₀) q S D => (a.variable_condition_extend v₀ (c v₀) q).y v) - half_support_integral fun v : S => a.y v) *
        Real.log (Fintype.card M) := by
    induction D using Finset.induction_on with
    | empty => rw [linear_forms_lift_empty F a v₀ _ q h0, half_support_integral_lift_empty, sub_self, zero_mul, add_zero]
    | insert p D _ ih => linarith [lift_cost_insert_le F a v₀ q c h0 S hc h₀ D p]
  simpa only [linear_forms_lift_univ, half_support_integral_lift_univ] using key univ

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M] (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x) (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem lift_cost_add_support_le (D : Finset Q) {p : Q} (hp : p ∉ D) : finite_set_mass F a v₀ (c v₀) q D +
    ((half_support_integral fun v : lift_vertex_finset a v₀ (c v₀) q univ (insert p D) => (a.variable_condition_extend v₀ (c v₀) q).y v) -
      half_support_integral fun v : lift_vertex_finset a v₀ (c v₀) q univ D => (a.variable_condition_extend v₀ (c v₀) q).y v) * Real.log (Fintype.card M) ≤
    finite_set_mass F a v₀ (c v₀) q (insert p D) := by
  classical
  have hoff : ∀ v ∉ lift_vertex_finset a v₀ (c v₀) q univ D, ∃ p' ∉ D, v = .inr p' := by
    rintro (v | v) wed_100
    · exact absurd (inl_mem_disjSum.2 (mem_univ v)) wed_100
    · exact ⟨v, fun h => wed_100 (inr_mem_disjSum.2 h), rfl⟩
  have hD := finite_configuration_weight_ne_zero a v₀ (c v₀) q h0 D
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.variable_condition_extend v₀ (c v₀) q).X v) := Sum.rec ρ fun _ => MulAction.toPermHom Γ M
  have h1 := pretransitive_permutation_family F ρ' hD (fun g z => ?_) (wt := (a.variable_condition_extend v₀ (c v₀) q).wt)
    (Sum.rec hw fun _ _ _ => rfl) (lift_vertex_finset a v₀ (c v₀) q univ D) (fun v wed_100 z m => ?_) (fun v wed_100 m => ?_)
    (inl_mem_disjSum.2 (mem_univ v₀)) (int_100 a v₀ q c) hc (a.variable_condition_extend v₀ (c v₀) q).y (.inr p)
  · have h2 := (canonical_tensor_functional F.toMonotoneTensorFunctional (a.variable_condition_extend v₀ (c v₀) q).y).weighted_tensor_size_le_of_pullback (X := fun v => (a.variable_condition_extend v₀ (c v₀) q).X v × M)
      (S := marked_coordinate_weight {.inl v₀} (.inr p) (int_100 a v₀ q c) (finite_configuration_weight a v₀ (c v₀) q D))
      (T := finite_configuration_weight a v₀ (c v₀) q (insert p D))
      (Sum.rec (fun _ x => x.1) fun p' x => if p' = p then x.2 else x.1) (fun z => ?_)
      ((based_comparison_of_equal_weights (singleton_nonempty _) (fun x _ v wed_100 v' hv' => by
        rw [mem_singleton.1 wed_100, mem_singleton.1 hv']) _).local_factor_congruence hD)
      (ws := fun v x => (a.variable_condition_extend v₀ (c v₀) q).wt v x.1) (wt := (a.variable_condition_extend v₀ (c v₀) q).wt)
      (Sum.rec (fun _ _ => le_rfl) fun _ _ => le_rfl)
    · rw [← lift_vertex_finset_insert] at h1
      exact (add_right_comm ..).trans_le (add_le_add_left (h1.trans h2) a.wei_121)
    · rw [configuration_weight_insert]
      refine if_congr ?_ (if_congr (forall₂_congr fun p' hp' => Eq.congr_left ?_) rfl rfl) rfl
      · exact (forall_congr' fun u => imp_congr_left mem_singleton).trans <| forall_eq.trans <|
          eq_comm.trans (Eq.congr_left (ite_eq_left rfl).symm)
      · exact (ite_eq_right (ne_of_mem_of_not_mem hp' hp)).symm
  · refine if_congr (forall₂_congr fun p' _ => ?_) (hT g _) rfl
    exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
  · obtain ⟨p', hp', rfl⟩ := hoff v wed_100
    refine if_congr (forall₂_congr fun p'' hp'' => Eq.congr ?_ ?_) (congrArg a.T (funext fun v => ?_)) rfl
    · exact Function.update_of_ne (Sum.inr_injective.ne (ne_of_mem_of_not_mem hp'' hp')) ..
    · exact congrArg _ (Function.update_of_ne Sum.inl_ne_inr ..)
    · exact Function.update_of_ne Sum.inl_ne_inr ..
  · obtain ⟨p', -, rfl⟩ := hoff v wed_100
    rfl

theorem extended_forms_membership_bound : a.is_analytic_over_of_involution_preserving F + (half_support_integral (Sum.elim a.y q) - half_support_integral a.y) * Real.log (Fintype.card M) ≤
    (a.variable_condition_extend v₀ (c v₀) q).is_analytic_over_of_involution_preserving F := by
  have e₀ : (half_support_integral fun v : (univ : Finset a.V) => a.y v) = half_support_integral a.y :=
    half_support_integral_eq_of_range _ _ (by ext; simp)
  have e₁ : half_support_integral (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) = half_support_integral (Sum.elim a.y q) :=
    half_support_integral_eq_of_range _ _ (by ext; simp)
  have key (D : Finset Q) : a.is_analytic_over_of_involution_preserving F +
      ((half_support_integral fun v : lift_vertex_finset a v₀ (c v₀) q univ D => (a.variable_condition_extend v₀ (c v₀) q).y v) - half_support_integral a.y) *
        Real.log (Fintype.card M) ≤ finite_set_mass F a v₀ (c v₀) q D := by
    induction D using Finset.induction_on with
    | empty => rw [linear_forms_lift_empty F a v₀ _ q h0, half_support_integral_lift_empty, e₀, sub_self, zero_mul, add_zero]
    | insert p D hp ih => linarith [lift_cost_add_support_le F a v₀ q c ρ h0 hT hw hc D hp]
  simpa only [linear_forms_lift_univ, half_support_integral_lift_univ, e₁] using key univ
end

end Ari_102.FiniteConfigurations.FiniteFamilies_4
