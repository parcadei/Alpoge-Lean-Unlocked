module

public import P.PrimeDegreeBoundsMapCastIntMatrix_M40620

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteBlockFamilies
open Flat (half_support_integral)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : FiniteVariableFamily}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

theorem weighted_joint_law.joint_law_extension_bound [Nonempty M] (ha : weighted_joint_law a μ φ) (scaled_pair_sum : S → M) {U : Type} [Fintype U]
    [DecidableEq U] [Nonempty U] (y₀ : U → double_block_equiv) (hk : ∀ u, block_sum_compatible a φ (y₀ u) scaled_pair_sum) (q : Q → double_block_equiv)
    (hG : 0 < G) :
    (ext a μ φ scaled_pair_sum q).ex F G ≤
      a.ex F G * Real.exp ((half_support_integral (Sum.elim y₀ q) - half_support_integral y₀) * Real.log (Fintype.card M) / G) := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hp := weighted_joint_law_ext (μ := μ) (φ := φ) scaled_pair_sum y₀
  have h1 := (hp.prime_degree_bounds_map_cast_int_matrix ha (by rintro (w | u); exacts [block_sum_coordinate w, hk u])
    fun s => (scaled_pair_sum_norm_eq scaled_pair_sum y₀ s).le).ex_le_exp_mul F hG
  let c : ∀ v, (ext a μ φ scaled_pair_sum y₀).X v → M :=
    fun | .inl _, _ => Classical.arbitrary M | .inr _, m => m
  have hc : (ext a μ φ scaled_pair_sum y₀).variable_family_compatibility (univ.map .inr) c := by
    intro x hx u hu v wed_100
    obtain ⟨s, rfl⟩ := hp.exists_coordinate_representative hx
    obtain ⟨u, -, rfl⟩ := mem_map.1 hu
    obtain ⟨v, -, rfl⟩ := mem_map.1 wed_100
    rfl
  have hr : Set.range (fun v : (univ.map .inr : Finset (ext a μ φ scaled_pair_sum y₀).V) =>
      (ext a μ φ scaled_pair_sum y₀).y v) = Set.range y₀ := by
    ext p; constructor
    · rintro ⟨⟨v, wed_100⟩, rfl⟩; obtain ⟨u, -, rfl⟩ := mem_map.1 wed_100; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨⟨.inr u, mem_map_of_mem _ (mem_univ u)⟩, rfl⟩
  have h2 := FiniteVariableFamily.extension_cost_le F _ _ c hc (v₀ := .inr u₀) (mem_map_of_mem _ (mem_univ u₀)) q hG
  rw [half_support_integral_eq_of_range _ _ hr, half_support_integral_eq_of_range _ (Sum.elim y₀ q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hr])] at h2
  have h3 := (weighted_joint_law_ext (μ := μ) (φ := φ) scaled_pair_sum q).prime_degree_bounds_map_cast_int_matrix (hp.variable_condition_extend (.inr u₀) (c (.inr u₀)) q)
    (by rintro (w | p) s s' h; exacts [h (Sum.inl (Sum.inl w)) rfl, h (Sum.inr p) rfl])
    fun s => ((scaled_pair_sum_norm_eq (μ := μ) (φ := φ) scaled_pair_sum q s).trans
      ((scaled_pair_sum_norm_eq (μ := μ) (φ := φ) scaled_pair_sum y₀ s).symm.trans
        (extended_family_value (φ := extended_configuration_point a μ φ scaled_pair_sum y₀) _ _ _ s).symm)).le
  exact (h3.ex_le_exp_mul F hG).trans (h2.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
theorem exists_equivariant_permutation {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X,
      (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act (g : Γ) (x : X) : X := if h : ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have hact (g : Γ) (s) : act g (f s) = f (s.1, g • s.2) := by
    have h : ∃ s', f s = f s' := ⟨s, rfl⟩
    simp only [act, dite_eq_left_of_eq_true (eq_true h)]; exact hf g _ _ h.choose_spec.symm
  have hout (g : Γ) (x) (h : ¬ ∃ s, x = f s) : act g x = x := dite_eq_right_of_eq_false (eq_false h)
  let _ : MulAction Γ X :=
    { smul := act
      one_smul x := by
        by_cases h : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := h; exact (hact 1 s).trans (by rw [one_smul])
        · exact hout 1 x h
      mul_smul g h x := by
        change act _ _ = act _ (act _ _)
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx; rw [hact, hact, hact, mul_smul]
        · rw [hout _ _ hx, hout _ _ hx, hout _ _ hx] }
  exact ⟨MulAction.toPermHom Γ X, hact, fun g x hx => hout g x fun ⟨s, hs⟩ => hx s hs⟩

theorem weighted_joint_law.action_descends_of_compatible [MulAction.IsPretransitive Γ M] [Fintype I] {μ : I → ℚ}
    {φ : I × M → ∀ v, a.X v}
    (ha : weighted_joint_law a (fun s => μ s.1) φ)
    (hφ : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v₀ : a.V)
    (hk : block_sum_compatible a φ (a.y v₀) Prod.snd) (q : Q → double_block_equiv) (hG : 0 < G) :
    a.ex F G * Real.exp ((half_support_integral (Sum.elim a.y q) - half_support_integral a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  have hp := weighted_joint_law_ext (μ := fun s : I × M => μ s.1) (φ := φ) Prod.snd fun _ : Unit => a.y v₀
  have h1 :=
    (ha.prime_degree_bounds_map_cast_int_matrix hp (fun v => (block_sum_coordinate v).ext _ _) fun s => (scaled_pair_sum_norm_eq _ _ s).ge).ex_le_exp_mul F hG
  choose ρ hρ h_loc_17569 using fun w => exists_equivariant_permutation (Γ := Γ) (fun s : I × M => φ s w) (hφ w)
  let ρ₁ : ∀ v, Γ →* Equiv.Perm ((ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀).X v) :=
    fun | .inl w => ρ w | .inr _ => MulAction.toPermHom Γ M
  have key (g : Γ) (s) : (fun v => ρ₁ v g (extended_configuration_point a _ φ Prod.snd (fun _ : Unit => a.y v₀) s v)) =
      extended_configuration_point a (fun s => μ s.1) φ Prod.snd (fun _ : Unit => a.y v₀) (s.1, g • s.2) := by
    funext v; rcases v with w | _; exacts [hρ w g s, rfl]
  let c : (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀).X (Sum.inr ()) → M := id
  have h2 := FiniteVariableFamily.invariant_form_transport (Γ := Γ) (M := M) F
    (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀) ρ₁ (fun g x => by
      have hq := hp; unfold weighted_joint_law at hq; rw [hq, hq]; symm
      refine Fintype.sum_equiv ((Equiv.refl I).prodCongr (MulAction.toPerm g : Equiv.Perm M)) _ _
        fun s => ?_
      exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
        ⟨fun h => by subst h; exact key g s, fun h => by
        exact funext fun v => (ρ₁ v g).injective (congrFun (h.trans (key g s).symm) v)⟩ rfl rfl)
    (by
      rintro (w | _) g x
      · by_cases h : ∃ s, x = φ s w
        · obtain ⟨s, rfl⟩ := h; exact (congrArg (a.wt w) (hρ w g s)).trans (hw w g s)
        · exact congrArg (a.wt w) (h_loc_17569 w g x fun s hs => h ⟨s, hs⟩)
      · rfl) (Sum.inr ()) c (by intros; rfl) q hG
  have hr :
      Set.range (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀).y = Set.range a.y := by
    change Set.range (Sum.elim a.y fun _ : Unit => a.y v₀) = _
    rw [Set.Sum.elim_range, Set.range_const, Set.union_eq_left, Set.singleton_subset_iff]
    exact ⟨v₀, rfl⟩
  rw [half_support_integral_eq_of_range _ _ hr, half_support_integral_eq_of_range _ (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hr])] at h2
  have h3 := (hp.variable_condition_extend (Sum.inr ()) c q).prime_degree_bounds_map_cast_int_matrix
    (weighted_joint_law_ext (μ := fun s => μ s.1) (φ := φ) Prod.snd q)
    (by rintro ((w | _) | p); exacts [(block_sum_coordinate w).ext _ _, hk.ext _ _, extension_pair_sum_identity _ _ p])
    fun s => by
      have t1 := extended_family_value (φ := extended_configuration_point a _ φ Prod.snd fun _ : Unit => a.y v₀) (Sum.inr ()) c q s
      have t2 := scaled_pair_sum_norm_eq (μ := fun s => μ s.1) (φ := φ) Prod.snd (fun _ : Unit => a.y v₀) s
      have matrix_submodule_bound_combined := scaled_pair_sum_norm_eq (μ := fun s => μ s.1) (φ := φ) Prod.snd q s
      exact ((t1.trans t2).trans matrix_submodule_bound_combined.symm).le
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (h2.trans (h3.ex_le_exp_mul F hG))

end action
end Ari_102.FiniteConfigurations.FiniteBlockFamilies
