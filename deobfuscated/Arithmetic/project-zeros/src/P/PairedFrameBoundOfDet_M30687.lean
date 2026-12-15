module

public import P.InducedFunctionCondition_M41277

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open scoped Classical

open Module

namespace FiniteSpan_2

theorem trace_pi_eq_sum_diagonal {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (T : (ι → W) →ₗ[ℂ] ι → W) :
    LinearMap.trace ℂ (ι → W) T =
      ∑ i, LinearMap.trace ℂ W
        (LinearMap.proj i ∘ₗ T ∘ₗ LinearMap.single ℂ (fun _ : ι => W) i) := by
  have hT : T = ∑ i, LinearMap.single ℂ (fun _ : ι => W) i ∘ₗ (LinearMap.proj i ∘ₗ T) := by
    refine LinearMap.ext fun v => funext fun j => ?_
    simp [LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hT]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]

theorem trace_restrict_eq_trace_comp_projection {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (S : Submodule ℂ M) (T : M →ₗ[ℂ] M) (hT : ∀ x ∈ S, T x ∈ S)
    (P : M →ₗ[ℂ] M) (hP : ∀ x, P x ∈ S) (h_loc_14536 : ∀ x ∈ S, P x = x) :
    LinearMap.trace ℂ S (T.restrict hT) = LinearMap.trace ℂ M (T ∘ₗ P) := by
  have h1 : T.restrict hT = P.codRestrict S hP ∘ₗ (T ∘ₗ S.subtype) := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp [h_loc_14536 _ (hT x x.2)]
  rw [h1, LinearMap.trace_comp_comm']
  congr 1

theorem sum_subgroup_ite_eq {G : Type*} [Group G] (H : Subgroup G) [Fintype H] (a : G)
    (F : H → ℂ) :
    (∑ h : H, if (h : G) = a then F h else 0) = if ha : a ∈ H then F ⟨a, ha⟩ else 0 := by
  split_ifs with ha
  · rw [Fintype.sum_eq_single ⟨a, ha⟩]
    · simp
    · intro h eva_108
      rw [if_neg]
      exact fun e => eva_108 (Subtype.ext e)
  · refine Finset.sum_eq_zero fun h _ => ?_
    rw [if_neg]
    rintro rfl
    exact ha h.2

theorem inv_mul_eq_inv_iff_conjugate {G : Type*} [Group G] (h y g : G) :
    h⁻¹ * (y⁻¹ * g) = y⁻¹ ↔ h = y⁻¹ * g * y := by
  constructor
  · intro e
    calc h = h * y⁻¹ * y := by group
      _ = h * (h⁻¹ * (y⁻¹ * g)) * y := by rw [e]
      _ = y⁻¹ * g * y := by group
  · rintro rfl
    group

variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G) {W : Type*} [AddCommGroup W]
  [Module ℂ W] (τ : Representation ℂ H W)

def function_submodule : Submodule ℂ (G → W) where
  carrier := {f | ∀ (h : H) (x : G), f (h * x) = τ h (f x)}
  add_mem' := by
    intro f g hf hg h x
    simp [hf h x, hg h x]
  zero_mem' := by
    intro h x
    simp
  smul_mem' := by
    intro c f hf h x
    simp [hf h x]

def translation_linear_map_1 (g : G) : (G → W) →ₗ[ℂ] G → W where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def paired_frame_bound_of_det : (G → W) →ₗ[ℂ] G → W where
  toFun f x := (Nat.card H : ℂ)⁻¹ • ∑ h : H, τ h⁻¹ (f (h * x))
  map_add' f g := by
    funext x
    simp [Finset.sum_add_distrib, smul_add]
  map_smul' c f := by
    funext x
    simp [Finset.smul_sum, smul_comm c]

theorem mem_induced_iff {f : G → W} :
    f ∈ function_submodule H τ ↔ ∀ (h : H) (x : G), f (h * x) = τ h (f x) := Iff.rfl

theorem induced_projection_mem (f : G → W) : paired_frame_bound_of_det H τ f ∈ function_submodule H τ := by
  refine (mem_induced_iff H τ).2 fun k x => ?_
  simp only [paired_frame_bound_of_det, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight k⁻¹)]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [mul_assoc, map_mul]

theorem induced_projection_eq_self {f : G → W} (hf : f ∈ function_submodule H τ) : paired_frame_bound_of_det H τ f = f := by
  funext x
  have hτ : ∀ h : H, τ h⁻¹ (f (h * x)) = f x := fun h => by
    rw [(mem_induced_iff H τ).1 hf h x, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply]
  simp only [paired_frame_bound_of_det, LinearMap.coe_mk, AddHom.coe_mk, hτ, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.card_pos.ne'), one_smul]

theorem translate_mem_induced_space (g : G) :
    ∀ f ∈ function_submodule H τ, translation_linear_map_1 (W := W) g f ∈ function_submodule H τ := by
  intro f hf
  refine (mem_induced_iff H τ).2 fun h x => ?_
  show f (h * x * g) = τ h (f (x * g))
  rw [mul_assoc]
  exact (mem_induced_iff H τ).1 hf h (x * g)

noncomputable def induced_representation : Representation ℂ G (function_submodule H τ) where
  toFun g := (translation_linear_map_1 (W := W) g).restrict (translate_mem_induced_space H τ g)
  map_one' := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    show f.1 (x * 1) = f.1 x
    rw [mul_one]
  map_mul' g₁ g₂ := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    show f.1 (x * (g₁ * g₂)) = f.1 (x * g₁ * g₂)
    rw [mul_assoc]

theorem induced_projection_diagonal_block (g x : G) :
    LinearMap.proj x ∘ₗ (translation_linear_map_1 g ∘ₗ paired_frame_bound_of_det H τ) ∘ₗ LinearMap.single ℂ (fun _ : G => W) x =
      (Nat.card H : ℂ)⁻¹ • ∑ h : H, if (h : G) * (x * g) = x then τ h⁻¹ else 0 := by
  refine LinearMap.ext fun w => ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
    LinearMap.smul_apply, LinearMap.sum_apply]
  show (Nat.card H : ℂ)⁻¹ • ∑ h : H, τ h⁻¹ ((Pi.single x w : G → W) (h * (x * g))) = _
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem character_induced_eq_induced_character [FiniteDimensional ℂ W] (g : G) :
    (induced_representation H τ).character g = induced_function_condition H τ.character g := by
  show LinearMap.trace ℂ _ ((translation_linear_map_1 (W := W) g).restrict (translate_mem_induced_space H τ g)) = _
  rw [trace_restrict_eq_trace_comp_projection _ _ _ (paired_frame_bound_of_det H τ) (induced_projection_mem H τ)
    (fun f hf => induced_projection_eq_self H τ hf), trace_pi_eq_sum_diagonal]
  simp only [induced_projection_diagonal_block, map_smul, map_sum, apply_ite (LinearMap.trace ℂ W), map_zero,
    smul_eq_mul]
  rw [induced_function_condition, ← Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv G)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.inv H)]
  simp only [Equiv.inv_apply, inv_inv, Subgroup.coe_inv, inv_mul_eq_inv_iff_conjugate]
  exact sum_subgroup_ite_eq H _ (fun h => τ.character h)

theorem invariant_apply_mul {f : function_submodule H τ} (hf : f ∈ (induced_representation H τ).invariants)
    (x g : G) : f.1 (x * g) = f.1 x := by
  have := congrArg (fun u : function_submodule H τ => u.1 x) ((Representation.mem_invariants _ f).1 hf g)
  exact this

noncomputable def induced_invariants_equiv : (induced_representation H τ).invariants ≃ₗ[ℂ] τ.invariants where
  toFun f := ⟨f.1.1 1, (Representation.mem_invariants _ _).2 fun h => by
    rw [← (mem_induced_iff H τ).1 f.1.2 h 1, mul_one]
    simpa using invariant_apply_mul H τ f.2 1 h⟩
  invFun w := ⟨⟨fun _ => w.1, (mem_induced_iff H τ).2 fun h _ =>
      ((Representation.mem_invariants _ _).1 w.2 h).symm⟩,
    (Representation.mem_invariants _ _).2 fun _ => rfl⟩
  left_inv f := Subtype.ext (Subtype.ext (funext fun x => by
    show f.1.1 1 = f.1.1 x
    simpa using (invariant_apply_mul H τ f.2 1 x).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FiniteSpan_2

theorem finite_group_induction_principle : exists_rep_with_induced_character_and_invariants := by
  intro G _ _ H W _ _ _ τ
  exact ⟨FiniteSpan_2.function_submodule H τ, inferInstance, inferInstance, inferInstance,
    FiniteSpan_2.induced_representation H τ, FiniteSpan_2.character_induced_eq_induced_character H τ,
    LinearEquiv.finrank_eq (FiniteSpan_2.induced_invariants_equiv H τ)⟩

end ExtendedRiemannHypothesis_1
