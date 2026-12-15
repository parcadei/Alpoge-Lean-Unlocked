import Mathlib
import P.WeightedIrreducibilityBounds_M35656

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.box_residue
open Matrix LieAlgebra LieModule Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section h_arg_2907
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

abbrev natural_lie_representation (𝔨 : LieSubalgebra F (Matrix ι ι F)) : 𝔨 →ₗ⁅F⁆ Module.End F (ι → F) :=
  (Matrix.toLinAlgEquiv' (R := F) (n := ι)).toAlgHom.toLieHom.comp 𝔨.incl

@[reducible] def matrix_lie_ring_module (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieRingModule 𝔨 (ι → F) :=
  LieRingModule.compLieHom _ (natural_lie_representation 𝔨)
attribute [local instance] matrix_lie_ring_module
theorem matrix_lie_module (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieModule F 𝔨 (ι → F) := LieModule.compLieHom _ (natural_lie_representation 𝔨)
attribute [local instance] matrix_lie_module

theorem lie_eq_mul_vec {𝔨 : LieSubalgebra F (Matrix ι ι F)} (x : 𝔨) (v : ι → F) : ⁅x, v⁆ = (x : Matrix ι ι F) *ᵥ v := rfl

variable (𝔨 : LieSubalgebra F (Matrix ι ι F))

def normalizer_translate_submodule (g : GL ι F) (h : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨) (W : LieSubmodule F 𝔨 (ι → F)) :
    LieSubmodule F 𝔨 (ι → F) :=
  { W.toSubmodule.map g.1.mulVecLin with
    lie_mem := fun {x v} wed_100 => by
      obtain ⟨w, hw, rfl⟩ := wed_100
      refine ⟨((g⁻¹ : GL ι F).1 * x.1 * g.1) *ᵥ w, W.lie_mem (x := ⟨_, h x.1 x.2⟩) hw, ?_⟩
      show g.1 *ᵥ (((g⁻¹ : GL ι F).1 * x.1 * g.1) *ᵥ w) = x.1 *ᵥ (g.1 *ᵥ w)
      rw [mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul] }

theorem mul_vec_injective_of_unit (g : GL ι F) : Function.Injective g.1.mulVecLin := fun a b e => by
  have := congrArg ((g⁻¹ : GL ι F).1 *ᵥ ·) e
  simpa [mulVec_mulVec] using this

theorem map_lie_submodule_le_iff (g : GL ι F) (h) {W W' : LieSubmodule F 𝔨 (ι → F)} :
    normalizer_translate_submodule 𝔨 g h W ≤ normalizer_translate_submodule 𝔨 g h W' ↔ W ≤ W' := by
  rw [← LieSubmodule.toSubmodule_le_toSubmodule, ← LieSubmodule.toSubmodule_le_toSubmodule]
  exact Submodule.map_le_map_iff_of_injective (mul_vec_injective_of_unit g) _ _

theorem inverse_transport_submodule (g₁ g₂ : GL ι F) (e : g₂.1 * g₁.1 = 1) (h₁ h₂) (W : LieSubmodule F 𝔨 (ι → F)) :
    normalizer_translate_submodule 𝔨 g₂ h₂ (normalizer_translate_submodule 𝔨 g₁ h₁ W) = W := by
  ext v
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hw' : g₂.1 *ᵥ (g₁.1 *ᵥ w) = w := by rw [mulVec_mulVec, e, one_mulVec]
    show g₂.1 *ᵥ (g₁.1 *ᵥ w) ∈ W
    rw [hw']
    exact hw
  · intro wed_100
    refine ⟨g₁.1 *ᵥ v, ⟨v, wed_100, rfl⟩, ?_⟩
    show g₂.1 *ᵥ (g₁.1 *ᵥ v) = v
    rw [mulVec_mulVec, e, one_mulVec]

def lie_submodule_order_iso (g : GL ι F) (h : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨) (h' : ∀ x ∈ 𝔨, g.1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨) :
    LieSubmodule F 𝔨 (ι → F) ≃o LieSubmodule F 𝔨 (ι → F) where
  toFun := normalizer_translate_submodule 𝔨 g h
  invFun := normalizer_translate_submodule 𝔨 g⁻¹ (by simpa using h')
  left_inv W := inverse_transport_submodule 𝔨 g g⁻¹ (Units.inv_mul g) _ _ W
  right_inv W := inverse_transport_submodule 𝔨 g⁻¹ g (Units.mul_inv g) _ _ W
  map_rel_iff' := map_lie_submodule_le_iff 𝔨 g h

def coordinate_lie_submodule : LieSubmodule F 𝔨 (ι → F) := sSup {W | IsAtom W}

theorem map_canonical_submodule_le (g : GL ι F) (h : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨)
    (h' : ∀ x ∈ 𝔨, g.1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨) : normalizer_translate_submodule 𝔨 g h (coordinate_lie_submodule 𝔨) ≤ coordinate_lie_submodule 𝔨 := by
  show lie_submodule_order_iso 𝔨 g h h' (coordinate_lie_submodule 𝔨) ≤ _
  rw [coordinate_lie_submodule, OrderIso.map_sSup]
  exact iSup₂_le fun W hW => le_sSup (((lie_submodule_order_iso 𝔨 g h h').isAtom_iff W).2 hW)

theorem conjugation_stable_lie_action {𝔲 : LieSubalgebra F (Matrix ι ι F)} (hk : 𝔨 ≤ 𝔲) [ComplementedLattice (LieSubmodule F 𝔲 (ι → F))]
    (Γ : Subgroup (GL ι F)) (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (hst : ∀ S : Submodule F (ι → F), (∀ g ∈ Γ, S.map g.1.mulVecLin = S) → ∀ x ∈ 𝔲, S.map x.mulVecLin ≤ S) :
    coordinate_lie_submodule 𝔨 = ⊤ := by
  have hS : ∀ g ∈ Γ, (coordinate_lie_submodule 𝔨).toSubmodule.map g.1.mulVecLin = (coordinate_lie_submodule 𝔨).toSubmodule := by
    intro g hg
    have h1 : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨 := by simpa using hΓ g⁻¹ (Γ.inv_mem hg)
    have h2 : ∀ x ∈ 𝔨, g.1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨 := hΓ g hg
    have h2' : ∀ x ∈ 𝔨, ((g⁻¹)⁻¹ : GL ι F).1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨 := by simpa using h2
    have h_loc_21736 : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * ((g⁻¹)⁻¹ : GL ι F).1 ∈ 𝔨 := by simpa using h1
    have diagonal_exponent_le_add_one : normalizer_translate_submodule 𝔨 g h1 (coordinate_lie_submodule 𝔨) ≤ coordinate_lie_submodule 𝔨 := map_canonical_submodule_le 𝔨 g h1 h2
    have term_le_of_neg_translate : normalizer_translate_submodule 𝔨 g⁻¹ h2' (coordinate_lie_submodule 𝔨) ≤ coordinate_lie_submodule 𝔨 := map_canonical_submodule_le 𝔨 g⁻¹ h2' h_loc_21736
    have iterate_bound_of_small_index : coordinate_lie_submodule 𝔨 ≤ normalizer_translate_submodule 𝔨 g h1 (coordinate_lie_submodule 𝔨) := by
      calc coordinate_lie_submodule 𝔨 = normalizer_translate_submodule 𝔨 g h1 (normalizer_translate_submodule 𝔨 g⁻¹ h2' (coordinate_lie_submodule 𝔨)) :=
            (inverse_transport_submodule 𝔨 g⁻¹ g (Units.mul_inv g) _ _ _).symm
        _ ≤ _ := (map_lie_submodule_le_iff 𝔨 g h1).2 term_le_of_neg_translate
    exact congrArg LieSubmodule.toSubmodule (le_antisymm diagonal_exponent_le_add_one iterate_bound_of_small_index)
  let S : LieSubmodule F 𝔲 (ι → F) :=
    { (coordinate_lie_submodule 𝔨).toSubmodule with
      lie_mem := fun {x v} wed_100 => hst _ hS x.1 x.2 ⟨v, wed_100, rfl⟩ }
  obtain ⟨C, hC⟩ := exists_isCompl S
  let C' : LieSubmodule F 𝔨 (ι → F) :=
    { C.toSubmodule with
      lie_mem := fun {x v} wed_100 => C.lie_mem (x := ⟨x.1, hk x.2⟩) wed_100 }
  rw [eq_top_iff]
  intro v _
  obtain ⟨s, hs, c, hc, rfl⟩ := (LieSubmodule.mem_sup _ _ _).1 (hC.sup_eq_top.ge (LieSubmodule.mem_top v))
  have hc0 : c = 0 := by
    rcases IsAtomic.eq_bot_or_exists_atom_le C' with h | ⟨a, ha, hle⟩
    · have hc' : c ∈ C' := hc
      rw [h] at hc'
      exact (LieSubmodule.mem_bot c).1 hc'
    · exfalso
      apply ha.1
      rw [eq_bot_iff]
      intro w hw
      have tez_100 : w ∈ S := (le_sSup ha : a ≤ coordinate_lie_submodule 𝔨) hw
      have twm_100 : w ∈ C := hle hw
      have analytic_tensor_entry : w ∈ S ⊓ C := (LieSubmodule.mem_inf _ _ _).2 ⟨tez_100, twm_100⟩
      rw [hC.inf_eq_bot] at analytic_tensor_entry
      exact (LieSubmodule.mem_bot w).2 ((LieSubmodule.mem_bot w).1 analytic_tensor_entry)
  subst hc0
  have hs' : s ∈ coordinate_lie_submodule 𝔨 := hs
  simpa using hs'

section
variable {L M : Type} [LieRing L] [LieAlgebra F L] [AddCommGroup M] [Module F M] [FiniteDimensional F M]
  [LieRingModule L M] [LieModule F L M] [IsAlgClosed F] [CharZero F]

theorem nilpotent_action_of_double_bracket_zero {n : L} (h : n ∈ lowerCentralSeries F L L 1) (c : ∀ y : L, ⁅n, ⁅n, y⁆⁆ = 0) :
    IsNilpotent (toEnd F L M n) := by
  have z : ∀ χ, (toEnd F L M n).maxGenEigenspace χ ≤ (toEnd F L M n).maxGenEigenspace 0 := fun χ => by
    rcases eq_or_ne χ 0 with rfl | d
    · exact le_rfl
    let G : LieSubmodule F L M := ⟨(toEnd F L M n).maxGenEigenspace χ, fun {y m} k => by
      simpa using lie_mem_maxGenEigenspace_toEnd (χ₁ := (0 : F)) (y := y)
        ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨2, by simp [pow_two, c]⟩) k⟩
    have q : LinearMap.trace F G (toEnd F L G n - χ • 1) = 0 := (LinearMap.isNilpotent_trace_of_isNilpotent
      (Module.End.isNilpotent_iff_of_finite.2 fun m => ((Module.End.mem_maxGenEigenspace _ _ _).1 m.2).imp fun k a =>
        Subtype.ext (Eq.trans (by
          clear a
          induction k with
          | zero => rfl
          | succ k i => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← i]; rfl) a))).eq_zero
    rw [map_sub, trace_toEnd_eq_zero_of_mem_lcs F L G le_rfl h, map_smul, LinearMap.trace_one] at q
    have : finrank F G = 0 := by simpa [d] using q
    exact ((Submodule.finrank_eq_zero (S := G.toSubmodule)).1 this).le.trans bot_le
  refine Module.End.isNilpotent_iff_of_finite.2 fun m => ?_
  simpa using (Module.End.mem_maxGenEigenspace _ _ _).1
    (iSup_le z ((Module.End.iSup_maxGenEigenspace_eq_top _).ge (Submodule.mem_top (x := m))))
end

theorem lie_ideal_top_eq_bot_of_nilpotent [ComplementedLattice (LieSubmodule F 𝔨 (ι → F))] (I : LieIdeal F 𝔨)
    (hI : ∀ b ∈ I, IsNilpotent (toEnd F 𝔨 (ι → F) b)) : ⁅I, (⊤ : LieSubmodule F 𝔨 (ι → F))⁆ = ⊥ := by
  set K := ⁅I, (⊤ : LieSubmodule F 𝔨 (ι → F))⁆ with hK
  obtain ⟨C, hC⟩ := exists_isCompl K
  have e : K = ⁅I, K ⊔ C⁆ := by rw [hC.sup_eq_top]
  rw [LieSubmodule.lie_sup] at e
  have h_le_1228 : ⁅I, C⁆ = ⊥ := by
    rw [eq_bot_iff, ← hC.inf_eq_bot]
    exact le_inf ((LieSubmodule.lie_le_iff _ _ _).2 fun x hx m _ => LieSubmodule.lie_mem_lie hx (LieSubmodule.mem_top m))
      ((LieSubmodule.lie_le_iff _ _ _).2 fun x _ m hm => C.lie_mem hm)
  rw [h_le_1228, sup_bot_eq] at e
  have szp_100 : ∀ j, K ≤ I.lcs (ι → F) j := by
    intro j
    induction j with
    | zero => exact le_top.trans (by rw [LieIdeal.lcs_zero])
    | succ j ih =>
      rw [LieIdeal.lcs_succ, e]
      exact (LieSubmodule.lie_le_iff _ _ _).2 fun x hx m hm => LieSubmodule.lie_mem_lie hx (ih hm)
  have hnil : LieModule.IsNilpotent I (ι → F) :=
    (LieModule.isNilpotent_iff_forall' (R := F)).2 fun b => hI b.1 b.2
  obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent F I (ι → F)
  rw [eq_bot_iff]
  intro v wed_100
  have hv' := szp_100 k wed_100
  rw [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_lcs_eq, hk] at hv'
  have h0 : v = 0 := by simpa using hv'
  simp [h0]

theorem lie_eq_zero_of_abelian_ideal [IsAlgClosed F] [CharZero F] [ComplementedLattice (LieSubmodule F 𝔨 (ι → F))]
    (A : LieIdeal F 𝔨) (hA : IsLieAbelian A) (a : 𝔨) (ha : a ∈ A) (x : 𝔨) : ⁅x, a⁆ = 0 := by
  let I : LieIdeal F 𝔨 := ⁅(⊤ : LieIdeal F 𝔨), A⁆
  have hI : ∀ b ∈ I, IsNilpotent (toEnd F 𝔨 (ι → F) b) := by
    intro b hb
    have h_loc_5200 : b ∈ A := ((LieSubmodule.lie_le_iff _ _ _).2 fun y _ m hm => A.lie_mem hm) hb
    refine nilpotent_action_of_double_bracket_zero ?_ fun y => ?_
    · rw [lowerCentralSeries_succ, lowerCentralSeries_zero]
      exact ((LieSubmodule.lie_le_iff _ _ _).2 fun y hy m _ => LieSubmodule.lie_mem_lie hy (LieSubmodule.mem_top m)) hb
    · have h1 : ⁅b, y⁆ ∈ A := lie_mem_left F 𝔨 A b y h_loc_5200
      exact congrArg Subtype.val (trivial_lie_zero A A ⟨b, h_loc_5200⟩ ⟨_, h1⟩)
  have h := lie_ideal_top_eq_bot_of_nilpotent 𝔨 I hI
  have hx : ⁅x, a⁆ ∈ I := LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) ha
  have hz : ∀ v : ι → F, ((⁅x, a⁆ : 𝔨) : Matrix ι ι F) *ᵥ v = 0 := fun v => by
    have := LieSubmodule.lie_mem_lie hx (LieSubmodule.mem_top v)
    rw [h] at this
    exact (LieSubmodule.mem_bot _).1 this
  apply Subtype.ext
  have : Matrix.toLin' ((⁅x, a⁆ : 𝔨) : Matrix ι ι F) = Matrix.toLin' 0 :=
    LinearMap.ext fun v => by simpa using hz v
  simpa using Matrix.toLin'.injective this

theorem is_killing_of_trivial_center [IsAlgClosed F] [CharZero F] [ComplementedLattice (LieSubmodule F 𝔨 (ι → F))]
    (hz : ∀ a : 𝔨, (∀ x : 𝔨, ⁅x, a⁆ = 0) → a = 0) : IsKilling F 𝔨 := by
  have : HasTrivialRadical F 𝔨 := (hasTrivialRadical_iff_no_abelian_ideals F 𝔨).2 fun A hA =>
    eq_bot_iff.2 fun a ha => (LieSubmodule.mem_bot a).2 (hz a fun x => lie_eq_zero_of_abelian_ideal 𝔨 A hA a ha x)
  infer_instance

theorem invariant_submodule_of_normalizer (hw : polynomial_valuation_condition_2) [CharZero F] {𝔲 : LieSubalgebra F (Matrix ι ι F)} (hu : IsKilling F 𝔲) (hk : 𝔨 ≤ 𝔲)
    (Γ : Subgroup (GL ι F)) (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (h_mem_439 : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) : ComplementedLattice (LieSubmodule F 𝔨 (ι → F)) := by
  haveI := hw F 𝔲 hu (ι → F)
  refine complementedLattice_of_sSup_atoms_eq_top (conjugation_stable_lie_action 𝔨 hk Γ hΓ fun S hS x hx => ?_)
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro v _
    rw [Subsingleton.elim v 0]
    exact S.zero_mem
  refine h_mem_439 S ?_ x hx
  calc ((fun γ : GL ι F => S.map γ.1.mulVecLin) '' Γ).encard ≤ ({S} : Set (Submodule F (ι → F))).encard :=
        Set.encard_le_encard (by rintro _ ⟨g, hg, rfl⟩; exact hS g hg)
    _ = 1 := Set.encard_singleton S
    _ ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos

end h_arg_2907

theorem lie_normalizer_of_killing (hw : polynomial_valuation_condition_2) (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
    (𝔱 𝔥 𝔫 𝔲 : LieSubalgebra F (Matrix ι ι F)) (Γ : Subgroup (GL ι F)) (hu : LieAlgebra.IsKilling F 𝔲)
    (h1 : 𝔱 ≤ 𝔥) (h2 : 𝔥 ≤ 𝔫) (h3 : 𝔫 ≤ 𝔲) (h5 : ∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0)
    (abv_100 : ∀ t ∈ 𝔱, (∀ x ∈ 𝔫, ⁅t, x⁆ = 0) → t = 0)
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔫, γ.1 * x * γ⁻¹.1 ∈ 𝔫)
    (h_mem_439 : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) : LieAlgebra.IsKilling F 𝔫 := by
  haveI := invariant_submodule_of_normalizer 𝔫 hw hu h3 Γ hΓ h_mem_439
  refine is_killing_of_trivial_center 𝔫 fun a ha => ?_
  have hat : a.1 ∈ 𝔱 := (h5 a.1 a.2).2 fun t ht => by
    simpa using congrArg Subtype.val (ha ⟨t, h2 (h1 ht)⟩)
  exact Subtype.ext (abv_100 a.1 hat fun x hx => by
    have h' : ⁅x, a.1⁆ = 0 := by simpa using congrArg Subtype.val (ha ⟨x, hx⟩)
    rw [← lie_skew, h', neg_zero])

section h_arg_11596
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
attribute [local instance] matrix_lie_ring_module matrix_lie_module

def associated_lie_subalgebra (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieSubalgebra F (Matrix ι ι F) where
  carrier := {z | (∀ x ∈ 𝔨, z * x = x * z) ∧ ∀ c : Matrix ι ι F, (∀ x ∈ 𝔨, c * x = x * c) → z * c = c * z}
  add_mem' := fun {a b} ha hb => ⟨fun x hx => by rw [add_mul, mul_add, ha.1 x hx, hb.1 x hx],
    fun c hc => by rw [add_mul, mul_add, ha.2 c hc, hb.2 c hc]⟩
  zero_mem' := ⟨fun x _ => by simp, fun c _ => by simp⟩
  smul_mem' := fun t {a} ha => ⟨fun x hx => by rw [smul_mul_assoc, mul_smul_comm, ha.1 x hx],
    fun c hc => by rw [smul_mul_assoc, mul_smul_comm, ha.2 c hc]⟩
  lie_mem' := fun {a b} ha hb => by
    have e : ⁅a, b⁆ = 0 := by rw [Ring.lie_def, ha.2 b hb.1, sub_self]
    rw [e]
    exact ⟨fun x _ => by simp, fun c _ => by simp⟩

theorem associated_subalgebra_commute {𝔨 : LieSubalgebra F (Matrix ι ι F)} {a b : Matrix ι ι F} (ha : a ∈ associated_lie_subalgebra 𝔨)
    (hb : b ∈ associated_lie_subalgebra 𝔨) : a * b = b * a := ha.2 b hb.1

instance associated_lie_subalgebra_abelian (𝔨 : LieSubalgebra F (Matrix ι ι F)) : IsLieAbelian (associated_lie_subalgebra 𝔨) :=
  ⟨fun a b => Subtype.ext (by
    show ⁅a.1, b.1⁆ = 0
    rw [Ring.lie_def, associated_subalgebra_commute a.2 b.2, sub_self])⟩

theorem associated_subalgebra_nilpotent (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieRing.IsNilpotent (associated_lie_subalgebra 𝔨) := inferInstance
attribute [local instance] associated_subalgebra_nilpotent

theorem commute_conjugates {g g' a b : Matrix ι ι F} (h1 : g * g' = 1) (h : a * b = b * a) :
    (g' * a * g) * (g' * b * g) = (g' * b * g) * (g' * a * g) := by
  have e : ∀ p q : Matrix ι ι F, (g' * p * g) * (g' * q * g) = g' * (p * q) * g := fun p q => by
    rw [show g' * p * g * (g' * q * g) = g' * p * (g * g') * q * g by simp only [mul_assoc], h1, mul_one]
    simp only [mul_assoc]
  rw [e, e, h]

theorem conjugation_cancel_1 {g g' : Matrix ι ι F} (h2 : g' * g = 1) (p : Matrix ι ι F) : g' * (g * p * g') * g = p := by
  rw [← mul_assoc, ← mul_assoc, h2, one_mul, mul_assoc, h2, mul_one]

theorem conjugate_mem_associated_lie_algebra {𝔨 : LieSubalgebra F (Matrix ι ι F)} {g g' : Matrix ι ι F} (h1 : g * g' = 1) (h2 : g' * g = 1)
    (hg : ∀ x ∈ 𝔨, g * x * g' ∈ 𝔨) (hg' : ∀ x ∈ 𝔨, g' * x * g ∈ 𝔨) {z : Matrix ι ι F} (hz : z ∈ associated_lie_subalgebra 𝔨) :
    g' * z * g ∈ associated_lie_subalgebra 𝔨 := by
  refine ⟨fun x hx => ?_, fun c hc => ?_⟩
  · have := commute_conjugates h1 (hz.1 _ (hg x hx))
    rwa [conjugation_cancel_1 h2] at this
  · have hc' : ∀ x ∈ 𝔨, (g * c * g') * x = x * (g * c * g') := fun x hx => by
      have := commute_conjugates h2 (hc _ (hg' x hx))
      rwa [conjugation_cancel_1 h1] at this
    have := commute_conjugates h1 (hz.2 _ hc')
    rwa [conjugation_cancel_1 h2] at this

section
variable (𝔷 : LieSubalgebra F (Matrix ι ι F)) [LieRing.IsNilpotent 𝔷]

theorem mem_gen_weight_space_iff_pow_mul_vec (χ : 𝔷 → F) (v : ι → F) : v ∈ genWeightSpace (ι → F) χ ↔
    ∀ z : 𝔷, ∃ k : ℕ, ((z.1 - χ z • (1 : Matrix ι ι F)) ^ k) *ᵥ v = 0 := by
  rw [mem_genWeightSpace]
  refine forall_congr' fun z => exists_congr fun k => ?_
  show ((toEnd F 𝔷 (ι → F) z - χ z • (1 : Module.End F (ι → F))) ^ k) v = 0 ↔ _
  have e : toEnd F 𝔷 (ι → F) z - χ z • (1 : Module.End F (ι → F)) =
      Matrix.toLinAlgEquiv' (R := F) (n := ι) (z.1 - χ z • 1) := by
    rw [map_sub, map_smul, map_one]
    rfl
  rw [e, ← map_pow]
  rfl

omit [LieRing.IsNilpotent 𝔷] in
theorem shifted_pow_conjugate_mul_vec {g g' z : Matrix ι ι F} (h1 : g * g' = 1) (c : F) (k : ℕ) (v : ι → F) :
    ((z - c • (1 : Matrix ι ι F)) ^ k) *ᵥ (g *ᵥ v) = g *ᵥ (((g' * z * g - c • (1 : Matrix ι ι F)) ^ k) *ᵥ v) := by
  have hs : SemiconjBy g (g' * z * g - c • (1 : Matrix ι ι F)) (z - c • (1 : Matrix ι ι F)) := by
    unfold SemiconjBy
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, ← mul_assoc, ← mul_assoc, h1, one_mul]
  rw [mulVec_mulVec, mulVec_mulVec, (hs.pow_right k).eq]

theorem mul_vec_mem_transported_weight_space {g g' : Matrix ι ι F} (h1 : g * g' = 1) (int_109 : ∀ z ∈ 𝔷, g' * z * g ∈ 𝔷) (χ : 𝔷 → F)
    {v : ι → F} (wed_100 : v ∈ genWeightSpace (ι → F) χ) :
    g *ᵥ v ∈ genWeightSpace (ι → F) (fun z : 𝔷 => χ ⟨g' * z.1 * g, int_109 z.1 z.2⟩) :=
  (mem_gen_weight_space_iff_pow_mul_vec 𝔷 _ _).2 fun z => by
    obtain ⟨k, hk⟩ := (mem_gen_weight_space_iff_pow_mul_vec 𝔷 χ v).1 wed_100 ⟨g' * z.1 * g, int_109 z.1 z.2⟩
    exact ⟨k, (shifted_pow_conjugate_mul_vec h1 _ k v).trans ((congrArg (g *ᵥ ·) hk).trans (mulVec_zero g))⟩
end

def character_weight_space (𝔨 : LieSubalgebra F (Matrix ι ι F)) (χ : associated_lie_subalgebra 𝔨 → F) : Submodule F (ι → F) :=
  (genWeightSpace (ι → F) χ).toSubmodule

theorem invariant_subspace_orbit_criterion [CharZero F] {𝔨 𝔲 : LieSubalgebra F (Matrix ι ι F)} (Γ : Subgroup (GL ι F))
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (h_mem_439 : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) (χ : associated_lie_subalgebra 𝔨 → F) :
    ∀ x ∈ 𝔲, (character_weight_space 𝔨 χ).map x.mulVecLin ≤ character_weight_space 𝔨 χ := by
  classical
  by_cases h0 : character_weight_space 𝔨 χ = ⊥
  · intro x _
    simp [h0]
  have hind : iSupIndep (character_weight_space 𝔨) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace F (associated_lie_subalgebra 𝔨) (ι → F))
  letI := hind.fintypeNeBotOfFiniteDimensional
  have hcard := hind.subtype_ne_bot_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hcard
  intro x hx
  refine h_mem_439 (character_weight_space 𝔨 χ) ?_ x hx
  calc ((fun γ : GL ι F => (character_weight_space 𝔨 χ).map γ.1.mulVecLin) '' Γ).encard
      ≤ (Set.range fun i : {χ // character_weight_space 𝔨 χ ≠ ⊥} => character_weight_space 𝔨 i.1).encard := Set.encard_le_encard ?_
    _ ≤ (Set.univ : Set {χ // character_weight_space 𝔨 χ ≠ ⊥}).encard := by rw [← Set.image_univ]; exact Set.encard_image_le _ _
    _ = Fintype.card {χ // character_weight_space 𝔨 χ ≠ ⊥} := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    _ ≤ Fintype.card ι := by exact_mod_cast hcard
  rintro _ ⟨γ, hγ, rfl⟩
  have hγ' : ∀ x ∈ 𝔨, (γ⁻¹ : GL ι F).1 * x * γ.1 ∈ 𝔨 := by simpa using hΓ γ⁻¹ (Γ.inv_mem hγ)
  have int_109 : ∀ z ∈ associated_lie_subalgebra 𝔨, (γ⁻¹ : GL ι F).1 * z * γ.1 ∈ associated_lie_subalgebra 𝔨 := fun z hz =>
    conjugate_mem_associated_lie_algebra (Units.mul_inv γ) (Units.inv_mul γ) (hΓ γ hγ) hγ' hz
  have hZ' : ∀ z ∈ associated_lie_subalgebra 𝔨, γ.1 * z * (γ⁻¹ : GL ι F).1 ∈ associated_lie_subalgebra 𝔨 := fun z hz =>
    conjugate_mem_associated_lie_algebra (Units.inv_mul γ) (Units.mul_inv γ) hγ' (hΓ γ hγ) hz
  set χ' : associated_lie_subalgebra 𝔨 → F := fun z => χ ⟨(γ⁻¹ : GL ι F).1 * z.1 * γ.1, int_109 z.1 z.2⟩ with hχ'
  have hχ : (fun z : associated_lie_subalgebra 𝔨 => χ' ⟨γ.1 * z.1 * (γ⁻¹ : GL ι F).1, hZ' z.1 z.2⟩) = χ := by
    funext z
    exact congrArg χ (Subtype.ext (conjugation_cancel_1 (Units.inv_mul γ) z.1))
  have he : (character_weight_space 𝔨 χ).map γ.1.mulVecLin = character_weight_space 𝔨 χ' := by
    apply le_antisymm
    · rintro _ ⟨v, wed_100, rfl⟩
      exact mul_vec_mem_transported_weight_space (associated_lie_subalgebra 𝔨) (Units.mul_inv γ) int_109 χ wed_100
    · intro u hu
      refine ⟨(γ⁻¹ : GL ι F).1 *ᵥ u, ?_, ?_⟩
      · have := mul_vec_mem_transported_weight_space (associated_lie_subalgebra 𝔨) (Units.inv_mul γ) hZ' χ' hu
        rw [hχ] at this
        exact this
      · show γ.1 *ᵥ ((γ⁻¹ : GL ι F).1 *ᵥ u) = u
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have eva_108 : character_weight_space 𝔨 χ' ≠ ⊥ := by
    rw [← he]
    intro hb
    apply h0
    rw [eq_bot_iff]
    intro v wed_100
    have hm : γ.1.mulVecLin v ∈ (character_weight_space 𝔨 χ).map γ.1.mulVecLin := ⟨v, wed_100, rfl⟩
    rw [hb, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    exact mul_vec_injective_of_unit γ (hm.trans (map_zero _).symm)
  exact ⟨⟨χ', eva_108⟩, he.symm⟩

theorem invariant_lie_subalgebra_criterion [CharZero F] [IsAlgClosed F] {𝔨 𝔲 : LieSubalgebra F (Matrix ι ι F)} (Γ : Subgroup (GL ι F))
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (h_mem_439 : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) {z : Matrix ι ι F} (hz : z ∈ associated_lie_subalgebra 𝔨)
    (hs : Module.End.IsSemisimple (Matrix.toLin' z)) : ∀ x ∈ 𝔲, z * x = x * z := by
  intro x hx
  have aev_102 : ∀ (χ : associated_lie_subalgebra 𝔨 → F) (v : ι → F), v ∈ genWeightSpace (ι → F) χ → z *ᵥ v = χ ⟨z, hz⟩ • v := by
    intro χ v wed_100
    have h1 : v ∈ (toEnd F (associated_lie_subalgebra 𝔨) (ι → F) ⟨z, hz⟩).maxGenEigenspace (χ ⟨z, hz⟩) :=
      (Module.End.mem_maxGenEigenspace _ _ _).2 ((mem_genWeightSpace _ _ _).1 wed_100 ⟨z, hz⟩)
    have hs' : (toEnd F (associated_lie_subalgebra 𝔨) (ι → F) ⟨z, hz⟩).IsSemisimple := hs
    rw [hs'.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at h1
    exact h1
  have htop := iSup_genWeightSpace_eq_top F (associated_lie_subalgebra 𝔨) (ι → F)
  have szp_100 : ∀ v : ι → F, z *ᵥ (x *ᵥ v) = x *ᵥ (z *ᵥ v) := by
    intro v
    have wed_100 : v ∈ (⨆ χ : associated_lie_subalgebra 𝔨 → F, genWeightSpace (ι → F) χ) := by
      rw [htop]
      exact LieSubmodule.mem_top v
    refine LieSubmodule.iSup_induction (fun χ => genWeightSpace (ι → F) χ)
      (motive := fun v => z *ᵥ (x *ᵥ v) = x *ᵥ (z *ᵥ v)) wed_100 ?_ ?_ ?_
    · intro χ w hw
      have hxw : x *ᵥ w ∈ genWeightSpace (ι → F) χ := invariant_subspace_orbit_criterion Γ hΓ h_mem_439 χ x hx ⟨w, hw, rfl⟩
      rw [aev_102 χ _ hxw, aev_102 χ w hw, mulVec_smul]
    · simp
    · intro a b ha hb
      simp only [mulVec_add, ha, hb]
  have e : Matrix.toLin' (z * x) = Matrix.toLin' (x * z) :=
    LinearMap.ext fun v => by simpa [mulVec_mulVec] using szp_100 v
  exact Matrix.toLin'.injective e

theorem semisimple_of_integral_realization [CharZero F] {c : ℕ} {x : Matrix ι ι F} (h : IntegralMatrixRealization c x) : Module.End.IsSemisimple (Matrix.toLin' x) := by
  have hp : Polynomial.aeval x (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C (i : F))) = 0 := by
    have h' : Polynomial.aeval x (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0 := h
    rw [← Polynomial.aeval_map_algebraMap F] at h'
    simpa [Polynomial.map_prod] using h'
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := ∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C (i : F))) ?_ ?_
  · apply Polynomial.Separable.squarefree
    rw [Polynomial.separable_prod_X_sub_C_iff']
    intro a _ b _ e
    exact_mod_cast e
  · have := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := F) (n := ι)).toAlgHom x
      (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C (i : F)))
    rw [hp, map_zero] at this
    exact this

theorem semisimple_of_integral_realization_1 [CharZero F] {𝔱 : LieSubalgebra F (Matrix ι ι F)} (hab : ∀ s ∈ 𝔱, ∀ t ∈ 𝔱, s * t = t * s)
    (commuting_matrix_polynomial_relation : 𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, IntegralMatrixRealization c x}) {x : Matrix ι ι F} (hx : x ∈ 𝔱) :
    Module.End.IsSemisimple (Matrix.toLin' x) := by
  have hle : Submodule.span F {x ∈ 𝔱 | ∃ c, IntegralMatrixRealization c x} ≤ 𝔱.toSubmodule := Submodule.span_le.2 fun y hy => hy.1
  have hx' := commuting_matrix_polynomial_relation hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨_, c, hc⟩ := hy
    exact semisimple_of_integral_realization hc
  | zero =>
    rw [map_zero]
    exact Module.End.isSemisimple_zero
  | add a b ha hb iha ihb =>
    rw [map_add]
    refine Module.End.IsSemisimple.add_of_commute ?_ iha ihb
    exact (map_mul (Matrix.toLinAlgEquiv' (R := F) (n := ι)) a b).symm.trans
      ((congrArg _ (hab a (hle ha) b (hle hb))).trans (map_mul _ b a))
  | smul t a ha iha =>
    rw [map_smul]
    exact Module.End.IsSemisimple_smul t iha

end h_arg_11596

theorem lie_subalgebra_of_killing (hw : polynomial_valuation_condition_2) (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
    (𝔱 𝔥 𝔫 𝔲 : LieSubalgebra F (Matrix ι ι F)) (Γ : Subgroup (GL ι F)) (hu : LieAlgebra.IsKilling F 𝔲)
    (h1 : 𝔱 ≤ 𝔥) (h2 : 𝔥 ≤ 𝔫) (h3 : 𝔫 ≤ 𝔲) (h4 : 𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, IntegralMatrixRealization c x})
    (h5 : ∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) (abv_100 : ∀ t ∈ 𝔱, (∀ x ∈ 𝔫, ⁅t, x⁆ = 0) → t = 0)
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔥, γ.1 * x * γ⁻¹.1 ∈ 𝔥)
    (h_mem_439 : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) : LieAlgebra.IsKilling F 𝔥 := by
  have hab : ∀ s ∈ 𝔱, ∀ t ∈ 𝔱, s * t = t * s := fun s hs t ht => by
    have e : t * s - s * t = 0 := by simpa [Ring.lie_def] using (h5 s (h2 (h1 hs))).1 hs t ht
    exact (sub_eq_zero.1 e).symm
  haveI := invariant_submodule_of_normalizer 𝔥 hw hu (h2.trans h3) Γ hΓ h_mem_439
  refine is_killing_of_trivial_center 𝔥 fun a ha => ?_
  have h_loc_22746 : ∀ x ∈ 𝔥, a.1 * x = x * a.1 := fun x hx => by
    have e : x * a.1 - a.1 * x = 0 := by simpa [Ring.lie_def] using congrArg Subtype.val (ha ⟨x, hx⟩)
    exact (sub_eq_zero.1 e).symm
  have hat : a.1 ∈ 𝔱 := (h5 a.1 (h2 a.2)).2 fun t ht => by
    rw [Ring.lie_def, h_loc_22746 t (h1 ht), sub_self]
  have int_109 : a.1 ∈ associated_lie_subalgebra 𝔥 := ⟨h_loc_22746, fun c hc => (hc a.1 a.2).symm⟩
  have hu' := invariant_lie_subalgebra_criterion Γ hΓ h_mem_439 int_109 (semisimple_of_integral_realization_1 hab h4 hat)
  exact Subtype.ext (abv_100 a.1 hat fun x hx => by rw [Ring.lie_def, hu' x (h3 hx), sub_self])

section h_arg_1862
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

theorem lie_eq_zero_of_semisimple_double_lie [CharZero F] [IsAlgClosed F] {t : Matrix ι ι F} (ht : Module.End.IsSemisimple (Matrix.toLin' t))
    {x : Matrix ι ι F} (h : ⁅t, ⁅t, x⁆⁆ = 0) : ⁅t, x⁆ = 0 := by
  set y := ⁅t, x⁆ with hy
  have h_loc_18247 : t * y = y * t := by
    have := h
    rw [Ring.lie_def, sub_eq_zero] at this
    exact this
  have wed_100 : ∀ μ : F, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' t) μ, y *ᵥ v = 0 := by
    intro μ v wed_100
    have hv' : t *ᵥ v = μ • v := by simpa using Module.End.mem_eigenspace_iff.1 wed_100
    have e1 : y *ᵥ v = t *ᵥ (x *ᵥ v) - μ • (x *ᵥ v) := by
      rw [hy, Ring.lie_def, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv', mulVec_smul]
    have e2 : t *ᵥ (y *ᵥ v) = μ • (y *ᵥ v) := by
      rw [mulVec_mulVec, h_loc_18247, ← mulVec_mulVec, hv', mulVec_smul]
    have hm : x *ᵥ v ∈ Module.End.maxGenEigenspace (Matrix.toLin' t) μ := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨2, ?_⟩
      rw [pow_two, Module.End.mul_apply]
      have a1 : (Matrix.toLin' t - μ • (1 : Module.End F (ι → F))) (x *ᵥ v) = y *ᵥ v := by
        rw [e1]
        simp
      rw [a1]
      simp [e2]
    rw [ht.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at hm
    rw [e1]
    have : t *ᵥ (x *ᵥ v) = μ • (x *ᵥ v) := by simpa using hm
    rw [this, sub_self]
  have htop := ht.iSup_eigenspace_eq_top
  have szp_100 : ∀ v, y *ᵥ v = 0 := by
    intro v
    have height_cons_one_le_sum : v ∈ ⨆ μ : F, Module.End.eigenspace (Matrix.toLin' t) μ := by
      rw [htop]
      exact Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun v => y *ᵥ v = 0) _ height_cons_one_le_sum (fun μ w hw => wed_100 μ w hw) (by simp) ?_
    intro a b ha hb
    rw [mulVec_add, ha, hb, add_zero]
  exact Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using szp_100 v)

abbrev relative_lie_subalgebra (𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)) : LieSubalgebra F 𝔫 := 𝔱.comap 𝔫.incl

theorem is_cartan_of_self_centralizing [CharZero F] [IsAlgClosed F] {𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)} (h : 𝔱 ≤ 𝔫)
    (commuting_matrix_polynomial_relation : 𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, IntegralMatrixRealization c x})
    (h5 : ∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) : (relative_lie_subalgebra 𝔱 𝔫).IsCartanSubalgebra := by
  have hab : ∀ s ∈ 𝔱, ∀ t ∈ 𝔱, s * t = t * s := fun s hs t ht => by
    have e : t * s - s * t = 0 := by simpa [Ring.lie_def] using (h5 s (h hs)).1 hs t ht
    exact (sub_eq_zero.1 e).symm
  haveI : IsLieAbelian (relative_lie_subalgebra 𝔱 𝔫) := ⟨fun a b => by
    apply Subtype.ext
    apply Subtype.ext
    show a.1.1 * b.1.1 - b.1.1 * a.1.1 = 0
    rw [hab a.1.1 a.2 b.1.1 b.2, sub_self]⟩
  refine ⟨inferInstance, le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)⟩
  rw [LieSubalgebra.mem_normalizer_iff'] at hx
  show x.1 ∈ 𝔱
  refine (h5 x.1 x.2).2 fun t ht => ?_
  have hm : ⁅t, x.1⁆ ∈ 𝔱 := hx ⟨t, h ht⟩ ht
  have h2 : ⁅t, ⁅t, x.1⁆⁆ = 0 := by
    rw [Ring.lie_def, hab t ht _ hm, sub_self]
  exact lie_eq_zero_of_semisimple_double_lie (semisimple_of_integral_realization_1 hab commuting_matrix_polynomial_relation ht) h2
end h_arg_1862

section h_arg_1364
variable {F ι : Type} [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
attribute [local instance] matrix_lie_ring_module matrix_lie_module

theorem commute_projection_of_invariant {p q : Submodule F (ι → F)} (hpq : IsCompl p q) (f : Module.End F (ι → F))
    (hp : ∀ v ∈ p, f v ∈ p) (hq : ∀ v ∈ q, f v ∈ q) : f * p.projection q hpq = p.projection q hpq * f := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (show v ∈ p ⊔ q by rw [hpq.sup_eq_top]; exact Submodule.mem_top)
  simp only [Module.End.mul_apply, map_add, Submodule.projection_apply_of_mem_left hpq ha,
    Submodule.projection_apply_of_mem_right hpq hb, Submodule.projection_apply_of_mem_left hpq (hp a ha),
    Submodule.projection_apply_of_mem_right hpq (hq b hb), map_zero, add_zero]

variable (𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)) [(relative_lie_subalgebra 𝔱 𝔫).IsCartanSubalgebra]
local notation "𝐇" => relative_lie_subalgebra 𝔱 𝔫

theorem mem_gen_weight_space_iff (μ : 𝐇 → F) (v : ι → F) : v ∈ genWeightSpace (ι → F) μ ↔
    ∀ h : 𝐇, ∃ k : ℕ, ((h.1.1 - μ h • (1 : Matrix ι ι F)) ^ k) *ᵥ v = 0 := by
  rw [mem_genWeightSpace]
  refine forall_congr' fun h => exists_congr fun k => ?_
  show ((toEnd F 𝐇 (ι → F) h - μ h • (1 : Module.End F (ι → F))) ^ k) v = 0 ↔ _
  have e : toEnd F 𝐇 (ι → F) h - μ h • (1 : Module.End F (ι → F)) =
      Matrix.toLinAlgEquiv' (R := F) (n := ι) (h.1.1 - μ h • 1) := by
    rw [map_sub, map_smul, map_one]
    rfl
  rw [e, ← map_pow]
  rfl

def evaluation_submodule (S : Set (𝐇 → F)) : Submodule F (ι → F) := ⨆ μ ∈ S, (genWeightSpace (ι → F) μ).toSubmodule

theorem complementary_weight_submodules (S : Set (𝐇 → F)) : IsCompl (evaluation_submodule 𝔱 𝔫 S) (evaluation_submodule 𝔱 𝔫 Sᶜ) := by
  have hind : iSupIndep fun μ : 𝐇 → F => (genWeightSpace (ι → F) μ).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace F 𝐇 (ι → F))
  refine ⟨hind.disjoint_biSup_biSup disjoint_compl_right, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
  have htop : (⨆ μ : 𝐇 → F, (genWeightSpace (ι → F) μ).toSubmodule) = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top F 𝐇 (ι → F), LieSubmodule.top_toSubmodule]
  rw [← htop]
  refine iSup_le fun μ => ?_
  by_cases h : μ ∈ S
  · exact le_sup_of_le_left (le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) h)
  · exact le_sup_of_le_right (le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) (show μ ∈ Sᶜ from h))

theorem map_weight_submodule (S : Set (𝐇 → F)) (f : Module.End F (ι → F)) (σ : (𝐇 → F) → (𝐇 → F))
    (hσ : ∀ μ, σ μ ∈ S ↔ μ ∈ S)
    (hf : ∀ μ, ∀ v ∈ genWeightSpace (ι → F) μ, f v ∈ genWeightSpace (ι → F) (σ μ)) :
    (∀ v ∈ evaluation_submodule 𝔱 𝔫 S, f v ∈ evaluation_submodule 𝔱 𝔫 S) ∧ ∀ v ∈ evaluation_submodule 𝔱 𝔫 Sᶜ, f v ∈ evaluation_submodule 𝔱 𝔫 Sᶜ := by
  have key : ∀ T : Set (𝐇 → F), (∀ μ, σ μ ∈ T ↔ μ ∈ T) → evaluation_submodule 𝔱 𝔫 T ≤ (evaluation_submodule 𝔱 𝔫 T).comap f :=
    fun T hT => iSup₂_le fun μ hμ v wed_100 =>
      le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) ((hT μ).2 hμ) (hf μ v wed_100)
  exact ⟨fun v wed_100 => key S hσ wed_100, fun v wed_100 => key Sᶜ (fun μ => not_congr (hσ μ)) wed_100⟩

def function_family_matrix (S : Set (𝐇 → F)) : Matrix ι ι F :=
  LinearMap.toMatrix' ((evaluation_submodule 𝔱 𝔫 S).projection (evaluation_submodule 𝔱 𝔫 Sᶜ) (complementary_weight_submodules 𝔱 𝔫 S))

theorem projection_eq_complementary_projection (S : Set (𝐇 → F)) : Matrix.toLin' (function_family_matrix 𝔱 𝔫 S) =
    (evaluation_submodule 𝔱 𝔫 S).projection (evaluation_submodule 𝔱 𝔫 Sᶜ) (complementary_weight_submodules 𝔱 𝔫 S) :=
  Matrix.toLin'_toMatrix' _

theorem commute_of_weight_permutation (S : Set (𝐇 → F)) (x : Matrix ι ι F) (σ : (𝐇 → F) → (𝐇 → F)) (hσ : ∀ μ, σ μ ∈ S ↔ μ ∈ S)
    (hf : ∀ μ, ∀ v ∈ genWeightSpace (ι → F) μ, x *ᵥ v ∈ genWeightSpace (ι → F) (σ μ)) :
    function_family_matrix 𝔱 𝔫 S * x = x * function_family_matrix 𝔱 𝔫 S := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, projection_eq_complementary_projection]
  obtain ⟨h1, h2⟩ := map_weight_submodule 𝔱 𝔫 S (Matrix.toLin' x) σ hσ (fun μ v wed_100 => by simpa using hf μ v wed_100)
  exact (commute_projection_of_invariant _ _ h1 h2).symm

theorem semisimple_weight_matrix (S : Set (𝐇 → F)) : Module.End.IsSemisimple (Matrix.toLin' (function_family_matrix 𝔱 𝔫 S)) := by
  classical
  rw [projection_eq_complementary_projection]
  set p := (evaluation_submodule 𝔱 𝔫 S).projection (evaluation_submodule 𝔱 𝔫 Sᶜ) (complementary_weight_submodules 𝔱 𝔫 S) with hp
  have local_valuation_transfer_of_variable_family : p * p = p := LinearMap.ext fun v =>
    Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ v)
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := ∏ i ∈ ({0, 1} : Finset F), (Polynomial.X - Polynomial.C i)) ?_ ?_
  · apply Polynomial.Separable.squarefree
    rw [Polynomial.separable_prod_X_sub_C_iff']
    exact Set.injOn_id _
  · rw [Finset.prod_pair zero_ne_one]
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_zero, sub_zero, map_one]
    rw [mul_sub, mul_one, local_valuation_transfer_of_variable_family, sub_self]
end h_arg_1364

section h_arg_13143
variable {F ι : Type} [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
attribute [local instance] matrix_lie_ring_module matrix_lie_module
variable (𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)) [(relative_lie_subalgebra 𝔱 𝔫).IsCartanSubalgebra]
local notation "𝐇" => relative_lie_subalgebra 𝔱 𝔫

def intermediate_lie_submodule (𝔥 : LieSubalgebra F (Matrix ι ι F)) (h1 : 𝔱 ≤ 𝔥) : LieSubmodule F 𝐇 𝔫 where
  carrier := {y | y.1 ∈ 𝔥}
  add_mem' := fun ha hb => 𝔥.add_mem ha hb
  zero_mem' := 𝔥.zero_mem
  smul_mem' := fun c _ ha => 𝔥.smul_mem c ha
  lie_mem := fun {h _} hy => 𝔥.lie_mem (h1 h.2) hy

def lie_function_subgroup (𝔥 : LieSubalgebra F (Matrix ι ι F)) : AddSubgroup (𝐇 → F) :=
  AddSubgroup.closure {χ | ∃ e ∈ rootSpace 𝐇 χ, e ≠ 0 ∧ e.1 ∈ 𝔥}

def lie_weight_set (𝔥 : LieSubalgebra F (Matrix ι ι F)) (μ₀ : 𝐇 → F) : Set (𝐇 → F) := {μ | μ - μ₀ ∈ lie_function_subgroup 𝔱 𝔫 𝔥}

theorem add_mem_weight_class_iff (𝔥 : LieSubalgebra F (Matrix ι ι F)) (μ₀ χ : 𝐇 → F) (hχ : χ ∈ lie_function_subgroup 𝔱 𝔫 𝔥) (μ : 𝐇 → F) :
    χ + μ ∈ lie_weight_set 𝔱 𝔫 𝔥 μ₀ ↔ μ ∈ lie_weight_set 𝔱 𝔫 𝔥 μ₀ := by
  show χ + μ - μ₀ ∈ lie_function_subgroup 𝔱 𝔫 𝔥 ↔ μ - μ₀ ∈ lie_function_subgroup 𝔱 𝔫 𝔥
  rw [add_sub_assoc]
  exact (lie_function_subgroup 𝔱 𝔫 𝔥).add_mem_cancel_left hχ

theorem selected_matrix_mem_lie_subalgebra (𝔥 : LieSubalgebra F (Matrix ι ι F)) (h1 : 𝔱 ≤ 𝔥) (h2 : 𝔥 ≤ 𝔫) (μ₀ : 𝐇 → F) :
    function_family_matrix 𝔱 𝔫 (lie_weight_set 𝔱 𝔫 𝔥 μ₀) ∈ associated_lie_subalgebra 𝔥 := by
  refine ⟨fun x hx => ?_, fun c hc => ?_⟩
  · have hX : (⟨x, h2 hx⟩ : 𝔫) ∈ intermediate_lie_submodule 𝔱 𝔫 𝔥 h1 := hx
    rw [LieModule.eq_iSup_inf_genWeightSpace (N := intermediate_lie_submodule 𝔱 𝔫 𝔥 h1)] at hX
    exact LieSubmodule.iSup_induction _
      (motive := fun y : 𝔫 => function_family_matrix 𝔱 𝔫 (lie_weight_set 𝔱 𝔫 𝔥 μ₀) * y.1 = y.1 * function_family_matrix 𝔱 𝔫 (lie_weight_set 𝔱 𝔫 𝔥 μ₀)) hX
      (fun χ y hy => by
        obtain ⟨h_le_2894, h_arg_682⟩ := (LieSubmodule.mem_inf _ _ _).1 hy
        by_cases hy0 : y = 0
        · subst hy0
          simp
        refine commute_of_weight_permutation 𝔱 𝔫 _ y.1 (fun μ => (χ : 𝐇 → F) + μ)
          (add_mem_weight_class_iff 𝔱 𝔫 𝔥 μ₀ χ (AddSubgroup.subset_closure ⟨y, h_arg_682, hy0, h_le_2894⟩)) ?_
        intro μ v wed_100
        exact lie_mem_genWeightSpace_of_mem_genWeightSpace h_arg_682 wed_100)
      (by simp)
      (fun a b ha hb => by
        show function_family_matrix 𝔱 𝔫 _ * (a.1 + b.1) = (a.1 + b.1) * function_family_matrix 𝔱 𝔫 _
        rw [mul_add, add_mul, ha, hb])
  · refine commute_of_weight_permutation 𝔱 𝔫 _ c (fun μ => μ) (fun μ => Iff.rfl) ?_
    intro μ v wed_100
    show c *ᵥ v ∈ genWeightSpace (ι → F) μ
    rw [mem_gen_weight_space_iff] at wed_100 ⊢
    intro h
    obtain ⟨k, hk⟩ := wed_100 h
    refine ⟨k, ?_⟩
    have hcomm : Commute c (h.1.1 - μ h • (1 : Matrix ι ι F)) := by
      unfold Commute SemiconjBy
      rw [mul_sub, sub_mul, hc h.1.1 (h1 h.2), mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [mulVec_mulVec, ← (hcomm.pow_right k).eq, ← mulVec_mulVec, hk, mulVec_zero]

theorem weight_mem_selected_set (𝔥 : LieSubalgebra F (Matrix ι ι F))
    (hP : ∀ μ₀ : 𝐇 → F, ∀ x ∈ 𝔫, function_family_matrix 𝔱 𝔫 (lie_weight_set 𝔱 𝔫 𝔥 μ₀) * x = x * function_family_matrix 𝔱 𝔫 (lie_weight_set 𝔱 𝔫 𝔥 μ₀))
    (α : Weight F 𝐇 𝔫) : (α : 𝐇 → F) ∈ lie_function_subgroup 𝔱 𝔫 𝔥 := by
  obtain ⟨e, he, he0⟩ := α.exists_ne_zero
  have hex : ∃ μ : 𝐇 → F, ∃ w ∈ genWeightSpace (ι → F) μ, e.1 *ᵥ w ≠ 0 := by
    by_contra hno
    push_neg at hno
    apply he0
    have szp_100 : ∀ v : ι → F, e.1 *ᵥ v = 0 := by
      intro v
      have wed_100 : v ∈ ⨆ μ : 𝐇 → F, genWeightSpace (ι → F) μ := by
        rw [iSup_genWeightSpace_eq_top F 𝐇 (ι → F)]
        exact LieSubmodule.mem_top v
      exact LieSubmodule.iSup_induction _ (motive := fun v => e.1 *ᵥ v = 0) wed_100 (fun μ w hw => hno μ w hw)
        (mulVec_zero _) (fun a b ha hb => by rw [mulVec_add, ha, hb, add_zero])
    apply Subtype.ext
    exact Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using szp_100 v)
  obtain ⟨μ, w, hw, h_loc_21868⟩ := hex
  by_contra hα
  have hμ : μ ∈ lie_weight_set 𝔱 𝔫 𝔥 μ := by
    show μ - μ ∈ lie_function_subgroup 𝔱 𝔫 𝔥
    rw [sub_self]
    exact zero_mem _
  have h_loc_23872 : w ∈ evaluation_submodule 𝔱 𝔫 (lie_weight_set 𝔱 𝔫 𝔥 μ) :=
    le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) hμ hw
  have h_loc_1078 : e.1 *ᵥ w ∈ evaluation_submodule 𝔱 𝔫 (lie_weight_set 𝔱 𝔫 𝔥 μ)ᶜ := by
    refine le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule)
      (show (α : 𝐇 → F) + μ ∈ (lie_weight_set 𝔱 𝔫 𝔥 μ)ᶜ from ?_) (lie_mem_genWeightSpace_of_mem_genWeightSpace he hw)
    intro hm
    apply hα
    have : (α : 𝐇 → F) + μ - μ ∈ lie_function_subgroup 𝔱 𝔫 𝔥 := hm
    simpa using this
  have hc := congrArg (fun M => M *ᵥ w) (hP μ e.1 e.2)
  rw [← mulVec_mulVec, ← mulVec_mulVec] at hc
  have p1 : function_family_matrix 𝔱 𝔫 (lie_weight_set 𝔱 𝔫 𝔥 μ) *ᵥ w = w := by
    have := congrArg (fun f => f w) (projection_eq_complementary_projection 𝔱 𝔫 (lie_weight_set 𝔱 𝔫 𝔥 μ))
    simp only [Matrix.toLin'_apply] at this
    rw [this]
    exact Submodule.projection_apply_of_mem_left _ h_loc_23872
  have p2 : function_family_matrix 𝔱 𝔫 (lie_weight_set 𝔱 𝔫 𝔥 μ) *ᵥ (e.1 *ᵥ w) = 0 := by
    have := congrArg (fun f => f (e.1 *ᵥ w)) (projection_eq_complementary_projection 𝔱 𝔫 (lie_weight_set 𝔱 𝔫 𝔥 μ))
    simp only [Matrix.toLin'_apply] at this
    rw [this]
    exact Submodule.projection_apply_of_mem_right _ h_loc_1078
  rw [p1, p2] at hc
  exact h_loc_21868 hc.symm
end h_arg_13143

section h_arg_8930
theorem root_subset_of_neg_closed {ι K M N : Type} [Fintype ι] [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced] (S : Set ι)
    (hneg : ∀ i ∈ S, ∀ k, P.root k = -P.root i → k ∈ S)
    (log_height_add_le_of_finrank_le : ∀ i ∈ S, ∀ j ∈ S, ∀ k, P.root k = P.root i + P.root j → k ∈ S) :
    ∀ (l : List ι), (∀ j ∈ l, j ∈ S) → ∀ i, P.root i = (l.map P.root).sum → i ∈ S := by
  classical
  let B := P.posRootForm ℤ
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  intro hl i hi
  have hsum : B.posForm ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩
      ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩ =
      (l.map fun j => B.posForm ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩
        ⟨P.root j, Submodule.subset_span (Set.mem_range_self j)⟩).sum := by
    apply (algebraMap ℤ K).injective_int
    rw [B.algebraMap_posForm, map_list_sum, List.map_map]
    simp only [Function.comp_def, B.algebraMap_posForm]
    show B.form (P.root i) (P.root i) = _
    rw [hi, map_list_sum, List.map_map]
    rfl
  have hpos := B.zero_lt_posForm_apply_root i
  rw [hsum] at hpos
  have aux : ∀ l' : List ℤ, (∀ x ∈ l', x ≤ 0) → l'.sum ≤ 0 := fun l' h => by
    induction l' with
    | nil => simp
    | cons a t ih =>
      rw [List.sum_cons]
      exact add_nonpos (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
  obtain ⟨j, hjl, hj⟩ : ∃ j ∈ l, 0 < P.pairingIn ℤ i j := by
    by_contra hno
    push_neg at hno
    have : (l.map fun j => B.posForm ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩
        ⟨P.root j, Submodule.subset_span (Set.mem_range_self j)⟩).sum ≤ 0 :=
      aux _ fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact (B.posForm_apply_root_root_le_zero_iff i j).2 (hno j hj)
    exact absurd hpos (not_lt.2 this)
  by_cases hij : i = j
  · exact hij ▸ hl j hjl
  obtain ⟨k, hk⟩ := P.root_sub_root_mem_of_pairingIn_pos hj hij
  have h_le_562 := List.perm_cons_erase hjl
  have hk' : P.root k = ((l.erase j).map P.root).sum := by
    rw [hk, hi, (h_le_562.map P.root).sum_eq, List.map_cons, List.sum_cons, add_sub_cancel_left]
  have hlen : (l.erase j).length < n := by
    rw [← hn, List.length_erase_of_mem hjl]
    exact Nat.pred_lt (List.length_pos_of_mem hjl).ne'
  have h_mem_802 := ih _ hlen (l.erase j) rfl (fun x hx => hl x (List.mem_of_mem_erase hx)) k hk'
  exact log_height_add_le_of_finrank_le k h_mem_802 j (hl j hjl) i (by rw [hk]; abel)
end h_arg_8930

end finite_scale_index.BinaryPolynomial_1.box_residue
