module

public import P.PrimeDegreeBoundsMapCastIntMatrix_M40620

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteBlockFamilies
open Flat (half_support_integral)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : FiniteVariableFamily}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

theorem weighted_joint_law.joint_law_extension_bound [Nonempty M] (ha : weighted_joint_law a μ φ) (scaled_pair_sum : S → M) {U : Type} [Fintype U] [DecidableEq U]
    [Nonempty U] (y₀ : U → double_block_equiv) (hk : ∀ u, block_sum_compatible a φ (y₀ u) scaled_pair_sum) (q : Q → double_block_equiv) (hG : 0 < G) :
    (ext a μ φ scaled_pair_sum q).ex F G ≤
      a.ex F G * Real.exp ((half_support_integral (Sum.elim y₀ q) - half_support_integral y₀) * Real.log (Fintype.card M) / G) := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let a₁ := ext a μ φ scaled_pair_sum y₀
  have h₁ : weighted_joint_law a₁ μ (extended_configuration_point a μ φ scaled_pair_sum y₀) := weighted_joint_law_ext scaled_pair_sum y₀
  have hle : a₁.ex F G ≤ a.ex F G := by
    refine (h₁.prime_degree_bounds_map_cast_int_matrix ha ?_ fun s => (scaled_pair_sum_norm_eq scaled_pair_sum y₀ s).le).ex_le_exp_mul F hG
    rintro (v | u)
    exacts [block_sum_coordinate v, hk u]
  let T : Finset a₁.V := univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let c : ∀ v, a₁.X v → M := Sum.rec (fun _ _ => Classical.arbitrary M) fun _ m => m
  have hT : ∀ v ∈ T, ∃ u, v = .inr u := fun v wed_100 => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 wed_100
    exact ⟨u, rfl⟩
  have hmem : ∀ u, (.inr u : a₁.V) ∈ T := fun u => mem_map.2 ⟨u, mem_univ u, rfl⟩
  have h_loc_976 : a₁.variable_family_compatibility T c := fun x hx u hu v wed_100 => by
    obtain ⟨s, rfl⟩ := h₁.exists_coordinate_representative hx
    obtain ⟨u, rfl⟩ := hT u hu
    obtain ⟨v, rfl⟩ := hT v wed_100
    rfl
  have hrange : Set.range (fun v : T => a₁.y v) = Set.range y₀ := by
    ext p
    refine ⟨?_, fun ⟨u, hu⟩ => ⟨⟨.inr u, hmem u⟩, hu⟩⟩
    rintro ⟨⟨v, wed_100⟩, rfl⟩
    obtain ⟨u, rfl⟩ := hT v wed_100
    exact ⟨u, rfl⟩
  have h_loc_3797 := FiniteVariableFamily.extension_cost_le F a₁ T c h_loc_976 (hmem u₀) q hG
  rw [half_support_integral_eq_of_range _ y₀ hrange, half_support_integral_eq_of_range _ (Sum.elim y₀ q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at h_loc_3797
  have h_loc_2541 : (ext a μ φ scaled_pair_sum q).labelled_configuration_relation (a₁.variable_condition_extend (.inr u₀) (c (.inr u₀)) q) := by
    refine (weighted_joint_law_ext scaled_pair_sum q).prime_degree_bounds_map_cast_int_matrix (h₁.variable_condition_extend _ _ q) ?_ fun s =>
      ((scaled_pair_sum_norm_eq scaled_pair_sum q s).trans ((extended_family_value _ _ q s).trans (scaled_pair_sum_norm_eq scaled_pair_sum y₀ s)).symm).le
    rintro (v | p) s s' h
    exacts [h (.inl (.inl v)) rfl, h (.inr p) rfl]
  exact (h_loc_2541.ex_le_exp_mul F hG).trans (h_loc_3797.trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
theorem exists_equivariant_permutation {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X, (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act : Γ → X → X := fun g x => if h : ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have h1 : ∀ g s, act g (f s) = f (s.1, g • s.2) := fun g s => by
    have h : ∃ s', f s = f s' := ⟨s, rfl⟩
    exact (dite_eq_left h).trans (hf g _ _ h.choose_spec.symm)
  have h0 : ∀ g x, (∀ s, x ≠ f s) → act g x = x := fun g x hx => dite_eq_right (not_exists.2 hx)
  let : MulAction Γ X :=
    { smul := act
      one_smul := fun x => by
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          exact (h1 1 s).trans (by rw [one_smul])
        · exact h0 1 x (not_exists.1 hx)
      mul_smul := fun g g' x => by
        change act (g * g') x = act g (act g' x)
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          rw [h1, h1, h1, mul_smul]
        · rw [h0 g' x (not_exists.1 hx), h0 g x (not_exists.1 hx), h0 _ x (not_exists.1 hx)] }
  exact ⟨MulAction.toPermHom Γ X, h1, h0⟩

theorem weighted_joint_law.action_descends_of_compatible [MulAction.IsPretransitive Γ M] [Fintype I] {μ : I → ℚ} {φ : I × M → ∀ v, a.X v}
    (ha : weighted_joint_law a (fun s => μ s.1) φ)
    (hφ : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v₀ : a.V)
    (hk : block_sum_compatible a φ (a.y v₀) Prod.snd) (q : Q → double_block_equiv) (hG : 0 < G) :
    a.ex F G * Real.exp ((half_support_integral (Sum.elim a.y q) - half_support_integral a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · rw [ha.expectation_eq_zero_of_is_empty, zero_mul]
    exact FiniteVariableFamily.ex_nonneg F G _
  let y₀ : Unit → double_block_equiv := fun _ => a.y v₀
  let a₁ := ext a (fun s => μ s.1) φ Prod.snd y₀
  let φ₁ := extended_configuration_point a (fun s => μ s.1) φ Prod.snd y₀
  have h₁ : weighted_joint_law a₁ (fun s => μ s.1) φ₁ := weighted_joint_law_ext _ y₀
  have hle : a.ex F G ≤ a₁.ex F G :=
    (ha.prime_degree_bounds_map_cast_int_matrix h₁ (fun v => (block_sum_coordinate v).ext _ _) fun s => (scaled_pair_sum_norm_eq _ y₀ s).ge).ex_le_exp_mul F hG
  have hφ₁ : ∀ v (g : Γ) s s', φ₁ s v = φ₁ s' v → φ₁ (s.1, g • s.2) v = φ₁ (s'.1, g • s'.2) v := by
    rintro (v | u) g s s' h
    exacts [hφ v g s s' h, congrArg (g • · : M → M) h]
  choose ρ hρ h_loc_17569 using fun v => exists_equivariant_permutation (fun s => φ₁ s v) (hφ₁ v)
  have hT : ∀ g x, a₁.T (fun v => ρ v g (x v)) = a₁.T x := fun g x => by
    rw [h₁, h₁, ← ((Equiv.refl I).prodCongr (MulAction.toPerm g)).sum_comp]
    refine sum_congr rfl fun s _ => congrArg (fun p => @ite ℚ p (Classical.propDecidable p) (μ s.1) 0) (propext ?_)
    exact ⟨fun h => funext fun v => (ρ v g).injective ((congrFun h v).trans (hρ v g s).symm),
      fun h => funext fun v => h ▸ hρ v g s⟩
  have hwt : ∀ v g x, a₁.wt v (ρ v g x) = a₁.wt v x := fun v g x => by
    by_cases hx : ∃ s, x = φ₁ s v
    · obtain ⟨s, rfl⟩ := hx
      rw [hρ]
      rcases v with v | u
      exacts [hw v g s, rfl]
    · rw [h_loc_17569 v g x (not_exists.1 hx)]
  have hC := FiniteVariableFamily.invariant_form_transport F a₁ ρ hT hwt (.inr ()) (fun m : M => m) (fun g m => hρ (.inr ()) g (i₀, m)) q hG
  have hrange : Set.range a₁.y = Set.range a.y := by
    refine (Set.Sum.elim_range _ _).trans (Set.union_eq_left.2 ?_)
    rintro _ ⟨u, rfl⟩
    exact ⟨v₀, rfl⟩
  rw [half_support_integral_eq_of_range a₁.y a.y hrange, half_support_integral_eq_of_range (Sum.elim a₁.y q) (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at hC
  have h_loc_2541 : (a₁.variable_condition_extend (.inr ()) (fun m : M => m) q).labelled_configuration_relation (ext a (fun s => μ s.1) φ Prod.snd q) := by
    refine (h₁.variable_condition_extend _ _ q).prime_degree_bounds_map_cast_int_matrix (weighted_joint_law_ext _ q) ?_ fun s =>
      (((extended_family_value _ _ q s).trans (scaled_pair_sum_norm_eq _ y₀ s)).trans (scaled_pair_sum_norm_eq _ q s).symm).le
    rintro ((v | u) | p)
    exacts [(block_sum_coordinate v).ext _ _, hk.ext _ _, extension_pair_sum_identity _ q p]
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans (hC.trans (h_loc_2541.ex_le_exp_mul F hG))

end action
end Ari_102.FiniteConfigurations.FiniteBlockFamilies
