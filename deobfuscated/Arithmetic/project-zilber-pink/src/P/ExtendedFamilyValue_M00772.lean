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

theorem pretransitive_permutation_family {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (F : Flat) {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I]
    [MulAction.IsPretransitive Γ I] (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ}
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ}
    (hw : ∀ v g x, wt v (ρ v g x) = wt v x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → double_block_equiv)
    (q : V) : (canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size T wt + ((half_support_integral fun v : (insert q S : Finset V) => y v) -
      half_support_integral fun v : S => y v) * Real.log (Fintype.card I) ≤
      (canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size (marked_coordinate_weight {u} q c T) fun v a => wt v a.1 := by
  classical
  rw [← le_sub_iff_add_le]
  refine (canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_fiber_support_transfer h0 wt fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ l, wt v l * (τ v l : ℝ)
  have h_loc_13446 : BasedComparisonFamily (weighted_sum_on_count_fibre (fun _ a => a) T n τ) (mat_100 T wt n b) :=
    based_comparison_of_support (fun v a => has_multiplicities a (τ v)) (fun _ a => a) (fun x hx => by
      beta_reduce at hx
      have hs : ∀ v, ∑ i, wt v (x v i) = b v := fun v => (hx v).trace_dual_embedding_orthogonality (wt v)
      simp [abs_eq_of_prime_dvd, mat_100, hx, hs])
      fun x hx => (multiplicities_and_nonvanishing hx).1
  have analytic_geometry := h_loc_13446.local_factor_congruence hτ
  haveI : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) :=
    ⟨fun x x' => ⟨_, funext fun i => (MulAction.exists_smul_eq Γ (x i) (x' i)).choose_spec⟩⟩
  have hSn : ∀ v ∉ S, ∀ (x : ∀ v, Fin n → X v) a, mat_100 T wt n b (Function.update x v a) =
      mat_100 T wt n b x := by
    intro v wed_100 x a
    have hs : ∀ w, ∑ i, wt w (Function.update x v a w i) = ∑ i, wt w (x w i) := fun w => by
      rcases eq_or_ne w v with rfl | h
      · simp [hS' _ wed_100]
      · rw [Function.update_of_ne h]
    have hp : exists_uniform_valuation_bound_of_is_algebraic n T (Function.update x v a) = exists_uniform_valuation_bound_of_is_algebraic n T x := prod_congr rfl fun i _ => by
      show T (fun w => Function.update x v a w i) = T fun w => x w i
      rw [show (fun w => Function.update x v a w i) = Function.update (fun w => x w i) v (a i) from
        funext fun w => Function.apply_update (fun w (z : Fin n → X w) => z i) x v a w, hS v wed_100]
    simp only [mat_100, hs, hp]
  have h2 := invariant_nonzero_tensor F (fun v => MonoidHom.mk' (fun g : Fin n → Γ =>
      Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext; simp [Equiv.Perm.mul_apply])
    (mat_100 T wt n b) analytic_geometry (fun g x => by simp [mat_100, exists_uniform_valuation_bound_of_is_algebraic, hw, hT]) S hSn hu (fun v a i => c v (a i))
    (fun g x => funext fun i => by simp [hc, Pi.smul_apply']) y q
  have hsup : ∀ z, marked_coordinate_weight {u} q (fun v a i => c v (a i)) (mat_100 T wt n b) z ≠ 0 →
      ∀ v, ∑ i, wt v ((z v).1 i) = b v := fun z hz v => by_contra fun wed_100 => hz (by
        simp only [marked_coordinate_weight, mat_100]; split_ifs with h1 h2 <;> first | rfl | exact absurd (h2 v) wed_100)
  have h3 := (canonical_tensor_functional F.toMonotoneTensorFunctional y).tensor_weight_of_restriction
    ((based_comparison_of_equal_weights (c := c) (singleton_nonempty u) (by simp) q).local_factor_congruence h0) (fun v a => wt v a.1)
    ((based_comparison_of_equal_weights (singleton_nonempty u) (by simp) q).local_factor_congruence analytic_geometry)
    (fun v (z : (Fin n → X v) × (Fin n → I)) => ∑ i, wt v (z.1 i) = b v)
    (fun _ z i => (z.1 i, z.2 i))
    (fun z hz => by
      beta_reduce at hz; rw [tensor_power_configuration]; simp [marked_coordinate_weight, mat_100, hz])
    hsup (w := ∑ v, b v) fun z hz => (sum_congr rfl fun v _ => (hsup z hz v).symm).le
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  have h1 := F.toMonotoneTensorFunctional.exists_residue_specialization h_loc_13446 y
  simp only [section_value_1] at h3 ⊢
  have h4 : weighted_degree_sum wt τ = ∑ v, b v := rfl
  linarith

variable (F : Flat) (a : FiniteVariableFamily) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V)
  (c : a.X v₀ → M)
  (q : Q → double_block_equiv)

open Classical in
def finite_configuration_weight (D : Finset Q) (z : ∀ v, (a.variable_condition_extend v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def lift_vertex_finset (S : Finset a.V) (D : Finset Q) : Finset (a.variable_condition_extend v₀ c q).V := S.disjSum D

private theorem configuration_nonzero_forces_coordinates {D : Finset Q} {z : ∀ v, (a.variable_condition_extend v₀ c q).X v}
    (h : finite_configuration_weight a v₀ c q D z ≠ 0) : ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) :=
  fun p hp => by_contra fun hn => h (by rw [finite_configuration_weight, if_neg fun h' => hn (h' p hp)])

theorem extended_family_value (z : ∀ v, (a.variable_condition_extend v₀ c q).X v) :
    (a.variable_condition_extend v₀ c q).norm_sum_le_homogeneous_card z = a.norm_sum_le_homogeneous_card fun v => z (.inl v) := by
  unfold FiniteVariableFamily.norm_sum_le_homogeneous_card
  congr 1
  exact (Fintype.sum_sum_type _).trans (by simp [FiniteVariableFamily.variable_condition_extend])

theorem configuration_weight_univ : finite_configuration_weight a v₀ c q univ = (a.variable_condition_extend v₀ c q).T := by
  funext z; simp only [finite_configuration_weight, FiniteVariableFamily.variable_condition_extend]; congr 1; simp

open Classical in
theorem configuration_weight_insert (D : Finset Q) (p : Q) (z : ∀ v, (a.variable_condition_extend v₀ c q).X v) :
    finite_configuration_weight a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then finite_configuration_weight a v₀ c q D z else 0 := by
  simp [finite_configuration_weight, ite_and]

theorem lift_vertex_finset_insert (S : Finset a.V) (D : Finset Q) (p : Q) :
    lift_vertex_finset a v₀ c q S (insert p D) = insert (.inr p) (lift_vertex_finset a v₀ c q S D) := by
  unfold lift_vertex_finset FiniteVariableFamily.variable_condition_extend
  ext (v | v) <;> simp

theorem half_support_integral_lift_empty (S : Finset a.V) :
    (half_support_integral fun v : lift_vertex_finset a v₀ c q S ∅ => (a.variable_condition_extend v₀ c q).y v) = half_support_integral fun v : S => a.y v :=
  half_support_integral_eq_of_range _ _ (by ext; unfold lift_vertex_finset FiniteVariableFamily.variable_condition_extend; simp [Sum.exists])

theorem half_support_integral_lift_univ (S : Finset a.V) :
    (half_support_integral fun v : lift_vertex_finset a v₀ c q S univ => (a.variable_condition_extend v₀ c q).y v) =
      half_support_integral (Sum.elim (fun v : S => a.y v) q) :=
  half_support_integral_eq_of_range _ _ (by ext; unfold lift_vertex_finset FiniteVariableFamily.variable_condition_extend; simp [Sum.exists])

theorem siegel_step_restrict_extend (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.SiegelGeneratorStep ((a.variable_condition_extend v₀ c q).restrict_ultrascale (finite_configuration_weight a v₀ c q D)) := by
  refine SiegelGeneratorStep.common_placement_uniqueness ⟨a.V ⊕ Q, Sum.elim a.y q, Sum.inl, id, fun _ => rfl, fun _ => rfl,
    fun z x x' => Sum.elim (fun v => x' (.inl v) = x v)
      (fun p => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp) z,
    ?_⟩ ?_ ?_ ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · simp [h v rfl, h' (.inl v) rfl]
    · simp [h' (.inr p) rfl]
  · intro x x' h0 hA
    obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(if_pos (configuration_nonzero_forces_coordinates a v₀ c q h0)).symm, (extended_family_value a v₀ c q x').ge⟩
  · intro x x₁ x₂ h1 h2 hA1 hA2
    ext (v | p)
    · exact Eq.trans (hA1 (.inl v)) (Eq.symm (hA2 (.inl v)))
    · by_cases hp : p ∈ D
      · rw [configuration_nonzero_forces_coordinates a v₀ c q h1 p hp, configuration_nonzero_forces_coordinates a v₀ c q h2 p hp]
        exact congrArg c (Eq.trans (hA1 (.inl v₀)) (Eq.symm (hA2 (.inl v₀))))
      · exact Eq.trans (hA1 (.inr p) hp) (Eq.symm (hA2 (.inr p) hp))
  · intro x hx
    refine ⟨fun | .inl v => x v | .inr p => if hp : p ∈ D then c (x v₀) else m₀ p hp, ?_, ?_⟩
    · simp only [FiniteVariableFamily.restrict_ultrascale]
      rwa [finite_configuration_weight, if_pos fun p hp => by simp [hp]; rfl]
    · rintro (v | p)
      exacts [rfl, fun hp => dif_neg hp]

theorem finite_configuration_weight_ne_zero (h0 : a.T ≠ 0) (D : Finset Q) : finite_configuration_weight a v₀ c q D ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun | .inl v => x v | .inr _ => c (x v₀), ?_⟩
  simp [finite_configuration_weight]
  exact ⟨fun _ _ => rfl, hx⟩

theorem siegel_generator_step_extend : a.SiegelGeneratorStep (a.variable_condition_extend v₀ c q) := by
  have := siegel_step_restrict_extend a v₀ c q univ fun p hp => (hp (mem_univ p)).elim
  rwa [configuration_weight_univ] at this

def finite_set_mass (D : Finset Q) : ℝ := ((a.variable_condition_extend v₀ c q).restrict_ultrascale (finite_configuration_weight a v₀ c q D)).is_analytic_over_of_involution_preserving F

private theorem extension_weight_formula (D : Finset Q) : finite_set_mass F a v₀ c q D =
    (canonical_tensor_functional F.toMonotoneTensorFunctional (a.variable_condition_extend v₀ c q).y).weighted_tensor_size (finite_configuration_weight a v₀ c q D) (a.variable_condition_extend v₀ c q).wt + a.wei_121 := rfl

theorem linear_forms_lift_empty (h0 : a.T ≠ 0) : finite_set_mass F a v₀ c q ∅ = a.is_analytic_over_of_involution_preserving F := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have h1 : ((a.variable_condition_extend v₀ c q).restrict_ultrascale (finite_configuration_weight a v₀ c q ∅)).SiegelGeneratorStep a :=
    SiegelGeneratorStep.comparison_of_reindex_on_support Sum.inl (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun z _ => if_pos (by simp))
      (fun _ _ _ => trivial) fun z _ => (extended_family_value a v₀ c q z).le
  exact le_antisymm (SiegelGeneratorStep.linear_forms_le_twice_bound F h1 (finite_configuration_weight_ne_zero a v₀ c q h0 ∅))
    (SiegelGeneratorStep.linear_forms_le_twice_bound F (siegel_step_restrict_extend a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem linear_forms_lift_univ : finite_set_mass F a v₀ c q univ = (a.variable_condition_extend v₀ c q).is_analytic_over_of_involution_preserving F := by
  rw [finite_set_mass, configuration_weight_univ]; rfl

variable (c : ∀ v, a.X v → M)

def int_100 : ∀ v, (a.variable_condition_extend v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem lift_cost_insert_le (h0 : a.T ≠ 0) (S : Finset a.V)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) :
    finite_set_mass F a v₀ (c v₀) q (insert p D) ≤ finite_set_mass F a v₀ (c v₀) q D +
      ((half_support_integral fun v : lift_vertex_finset a v₀ (c v₀) q S (insert p D) => (a.variable_condition_extend v₀ (c v₀) q).y v) -
        half_support_integral fun v : lift_vertex_finset a v₀ (c v₀) q S D => (a.variable_condition_extend v₀ (c v₀) q).y v) *
        Real.log (Fintype.card M) := by
  classical
  have h_mem_1440 : ∀ z, finite_configuration_weight a v₀ (c v₀) q D z ≠ 0 → ∀ u ∈ lift_vertex_finset a v₀ (c v₀) q S D,
      int_100 a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro z hz (v | p') hu
    · exact hc (fun v => z (.inl v)) (fun h' => hz (by rw [finite_configuration_weight, h', ite_self]))
        v (inl_mem_disjSum.1 hu) v₀ h₀
    · exact configuration_nonzero_forces_coordinates a v₀ (c v₀) q hz p' (inr_mem_disjSum.1 hu)
  have hf : ∀ z, finite_configuration_weight a v₀ (c v₀) q (insert p D) z = marked_coordinate_weight (lift_vertex_finset a v₀ (c v₀) q S D) (.inr p)
      (int_100 a v₀ q c) (finite_configuration_weight a v₀ (c v₀) q D) fun v => (z v, int_100 a v₀ q c v (z v)) := by
    intro z
    simp only [configuration_weight_insert, marked_coordinate_weight]
    split_ifs with hA hB hB
    · rfl
    · by_contra hz; exact hB fun u hu => (h_mem_1440 z hz u hu).trans hA.symm
    · exact (hA (hB _ (inl_mem_disjSum.2 h₀)).symm).elim
    · rfl
  have h1 := (canonical_tensor_functional F.toMonotoneTensorFunctional (a.variable_condition_extend v₀ (c v₀) q).y).weighted_tensor_size_le_of_pullback
    (fun v x => (x, int_100 a v₀ q c v x)) hf
    (finite_configuration_weight_ne_zero a v₀ (c v₀) q h0 _) (ws := (a.variable_condition_extend v₀ (c v₀) q).wt)
    (wt := fun v x => (a.variable_condition_extend v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  have h2 := FiniteNorm.marked_tensor_size_le F.toMonotoneTensorFunctional (S := lift_vertex_finset a v₀ (c v₀) q S D) (c := int_100 a v₀ q c)
    (finite_configuration_weight_ne_zero a v₀ (c v₀) q h0 D) (a.variable_condition_extend v₀ (c v₀) q).y (a.variable_condition_extend v₀ (c v₀) q).wt
    ⟨.inl v₀, inl_mem_disjSum.2 h₀⟩
    (fun x hx u hu v wed_100 => (h_mem_1440 x hx u hu).trans (h_mem_1440 x hx v wed_100).symm)
    (.inr p)
  rw [eval_eq_half_support_integral F, eval_eq_half_support_integral F, ← lift_vertex_finset_insert] at h2
  simp only [extension_weight_formula]
  linarith

theorem support_integral_difference_bound (h0 : a.T ≠ 0) (S : Finset a.V)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.variable_condition_extend v₀ (c v₀) q).is_analytic_over_of_involution_preserving F ≤ a.is_analytic_over_of_involution_preserving F +
      (half_support_integral (Sum.elim (fun v : S => a.y v) q) - half_support_integral fun v : S => a.y v) *
      Real.log (Fintype.card M) := by
  rw [← linear_forms_lift_univ, ← half_support_integral_lift_univ a v₀ (c v₀) q S]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => rw [linear_forms_lift_empty F a v₀ _ q h0, half_support_integral_lift_empty]; simp
  | @insert p D _ ih => linarith [lift_cost_insert_le F a v₀ q c h0 S hc h₀ D p]

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M]
  (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
  (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem lift_cost_add_support_le (D : Finset Q) {p : Q} (hp : p ∉ D) : finite_set_mass F a v₀ (c v₀) q D +
    ((half_support_integral fun v : lift_vertex_finset a v₀ (c v₀) q univ (insert p D) => (a.variable_condition_extend v₀ (c v₀) q).y v) -
      half_support_integral fun v : lift_vertex_finset a v₀ (c v₀) q univ D => (a.variable_condition_extend v₀ (c v₀) q).y v) *
      Real.log (Fintype.card M) ≤
    finite_set_mass F a v₀ (c v₀) q (insert p D) := by
  classical
  have h_loc_21394 : ∀ x x' : ∀ v, (a.variable_condition_extend v₀ (c v₀) q).X v, (∀ v, x (.inl v) = x' (.inl v)) →
      (∀ p ∈ D, x (.inr p) = x' (.inr p)) →
      finite_configuration_weight a v₀ (c v₀) q D x = finite_configuration_weight a v₀ (c v₀) q D x' := by
    intro x x' h1 h2
    simp +contextual [finite_configuration_weight, h1, h2]
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.variable_condition_extend v₀ (c v₀) q).X v) := fun
    | .inl v => ρ v
    | .inr _ => MulAction.toPermHom Γ M
  let f : ∀ v, (a.variable_condition_extend v₀ (c v₀) q).X v × M → (a.variable_condition_extend v₀ (c v₀) q).X v := fun
    | .inl _ => Prod.fst
    | .inr p' => fun x => if p' = p then x.2 else x.1
  have h1 := pretransitive_permutation_family F ρ' (finite_configuration_weight_ne_zero a v₀ (c v₀) q h0 D) (fun g x => by
      unfold finite_configuration_weight
      congr 1
      · refine propext (forall₂_congr fun p' _ => ?_)
        show g • @id M (x (.inr p')) = c v₀ (ρ v₀ g (x (.inl v₀))) ↔ _
        exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
      · exact hT g fun v => x (.inl v)) (wt := (a.variable_condition_extend v₀ (c v₀) q).wt)
    (by rintro (v | _) g x; exacts [hw v g x, rfl]) (lift_vertex_finset a v₀ (c v₀) q univ D)
    (by
      rintro (v | p') wed_100 x m
      · exact (wed_100 (inl_mem_disjSum.2 (mem_univ v))).elim
      · exact h_loc_21394 _ _ (fun v => Function.update_of_ne Sum.inl_ne_inr _ _) fun p'' hp'' =>
          Function.update_of_ne (fun h => wed_100 (inr_mem_disjSum.2 (by cases h; exact hp''))) _ _)
    (by rintro (v | _) wed_100 m; exacts [(wed_100 (inl_mem_disjSum.2 (mem_univ v))).elim, rfl])
    (inl_mem_disjSum.2 (mem_univ v₀)) (int_100 a v₀ q c) hc (a.variable_condition_extend v₀ (c v₀) q).y (.inr p)
  have hR := (based_comparison_of_equal_weights (c := int_100 a v₀ q c) (singleton_nonempty (Sum.inl v₀))
    (fun _ _ u hu v wed_100 => by rw [mem_singleton.1 hu, mem_singleton.1 wed_100]) (.inr p)).local_factor_congruence
    (finite_configuration_weight_ne_zero a v₀ (c v₀) q h0 D)
  have hf : ∀ z, marked_coordinate_weight {.inl v₀} (.inr p) (int_100 a v₀ q c) (finite_configuration_weight a v₀ (c v₀) q D) z =
      finite_configuration_weight a v₀ (c v₀) q (insert p D) fun v => f v (z v) := by
    intro z
    rw [configuration_weight_insert, h_loc_21394 (fun v => f v (z v)) (fun v => (z v).1) (fun _ => rfl)
      fun p' hp' => if_neg fun h : p' = p => hp (h ▸ hp')]
    simp only [marked_coordinate_weight, int_100, f, eq_self_iff_true, ↓reduceIte]
    exact if_congr ⟨fun h => (h _ (mem_singleton_self _)).symm,
      fun h u hu => by obtain rfl := mem_singleton.1 hu; exact h.symm⟩ rfl rfl
  have h2 := (canonical_tensor_functional F.toMonotoneTensorFunctional (a.variable_condition_extend v₀ (c v₀) q).y).weighted_tensor_size_le_of_pullback f hf hR
    (ws := fun v x => (a.variable_condition_extend v₀ (c v₀) q).wt v x.1) (wt := (a.variable_condition_extend v₀ (c v₀) q).wt)
    (by rintro (v | _) x <;> exact le_rfl)
  rw [← lift_vertex_finset_insert] at h1
  simp only [extension_weight_formula]
  linarith

theorem extended_forms_membership_bound : a.is_analytic_over_of_involution_preserving F + (half_support_integral (Sum.elim a.y q) - half_support_integral a.y) * Real.log (Fintype.card M) ≤
    (a.variable_condition_extend v₀ (c v₀) q).is_analytic_over_of_involution_preserving F := by
  have e1 : half_support_integral (Sum.elim a.y q) = half_support_integral (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) :=
    half_support_integral_eq_of_range _ _ (by ext; simp [Sum.exists])
  have e2 : half_support_integral a.y = half_support_integral fun v : (univ : Finset a.V) => a.y v := half_support_integral_eq_of_range _ _ (by ext; simp)
  rw [e1, e2, ← linear_forms_lift_univ, ← half_support_integral_lift_univ a v₀ (c v₀) q univ]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => rw [linear_forms_lift_empty F a v₀ _ q h0, half_support_integral_lift_empty]; simp
  | @insert p D hp ih => linarith [lift_cost_add_support_le F a v₀ q c ρ h0 hT hw hc D hp]
end

end Ari_102.FiniteConfigurations.FiniteFamilies_4
