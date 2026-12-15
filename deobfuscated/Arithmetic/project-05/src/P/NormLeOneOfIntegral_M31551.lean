import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.Integral

namespace ExplicitBounds_1.torsion_conjecture

section Jacobian
variable {Ω : Type} [Field Ω]

def fixing_subgroup_1 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end Jacobian

abbrev rational_alg_closure := AlgebraicClosure ℚ

abbrev padic_galois_group := IntermediateField ℚ rational_alg_closure

noncomputable abbrev number_field_extension_data_1 (k : padic_galois_group) := fixing_subgroup_1 (k : Set rational_alg_closure)

def is_frobenius_lift_1 {p : ℕ} [Fact p.Prime] (e : rational_alg_closure →+* PadicAlgCl p) (q : ℕ)
    (g : RingAut rational_alg_closure) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

def galois_level_condition (m : ℕ) (g : RingAut rational_alg_closure) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : rational_alg_closure →+* PadicAlgCl p), m < p ∧ is_frobenius_lift_1 e 1 g

def galois_subgroup_condition {k : padic_galois_group} (N : Subgroup (number_field_extension_data_1 k)) : Prop :=
  ∃ S : Finset rational_alg_closure, ∀ g : number_field_extension_data_1 k, (∀ z ∈ S, g.1 z = z) → g ∈ N

end ExplicitBounds_1.torsion_conjecture

namespace ExplicitBounds_1.torsion_conjecture

section MarkedSubalgebraFamily
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def padic_galois_condition : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

end MarkedSubalgebraFamily

end ExplicitBounds_1.torsion_conjecture

namespace ExplicitBounds_1.torsion_conjecture

open Filter

theorem norm_le_one_of_integral_2 {F : Type*} [NormedField F] [IsUltrametricDist F] {x : F}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := F))).mem_of_integral
    (hx.tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

theorem padic_norm_int_eq_one_1 (p : ℕ) [hp : Fact p.Prime] {d : ℤ} (h0 : d ≠ 0)
    (h : d.natAbs < p) :
    ‖(d : PadicAlgCl p)‖ = 1 := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    Padic.norm_intCast_eq_one_iff, Int.isCoprime_iff_gcd_eq_one]
  exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2
    (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.2 h0) h)).symm

theorem eventually_padic_integral {M : Type} [Field M] [NumberField M] (z : M) :
    ∀ᶠ m in atTop, ∀ (q : ℕ) [Fact q.Prime], m < q → ∀ ι : M →+* PadicAlgCl q, ‖ι z‖ ≤ 1 := by
  have hz : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨d, hd, hi⟩ := hz.exists_integral_multiple
  filter_upwards [eventually_ge_atTop d.natAbs] with m hm q _ hq ι
  have := norm_le_one_of_integral_2 (hi.map ι.toIntAlgHom)
  rw [map_zsmul, zsmul_eq_mul, norm_mul, padic_norm_int_eq_one_1 q hd (by
    omega), one_mul] at this
  exact this

end ExplicitBounds_1.torsion_conjecture

namespace ExplicitBounds_1.torsion_conjecture

variable {p : ℕ} [Fact p.Prime]

instance rational_closure_alg_closed : IsAlgClosure ℚ rational_alg_closure := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
  all_goals first | rfl | exact Subsingleton.elim _ _

instance rational_closure_galois : IsGalois ℚ rational_alg_closure := IsAlgClosure.isGalois ℚ rational_alg_closure

noncomputable def ring_aut_to_rational_alg_equiv : RingAut rational_alg_closure →* (rational_alg_closure ≃ₐ[ℚ] rational_alg_closure) where
  toFun g := { g with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem exists_number_field_stable_under_aut (S : Finset rational_alg_closure) :
    ∃ (L : padic_galois_group) (_ : FiniteDimensional ℚ L)
    (r : RingAut rational_alg_closure →* (L ≃ₐ[ℚ] L)), (∀ a ∈ S, a ∈ L) ∧ ∀ g (y : L),
      (r g y : rational_alg_closure) = g y := by
  let L := FiniteGaloisIntermediateField.adjoin ℚ (S : Set rational_alg_closure)
  have : Normal ℚ L.toIntermediateField := L.isGalois.to_normal
  exact ⟨L.toIntermediateField, inferInstance,
    (AlgEquiv.restrictNormalHom L).comp ring_aut_to_rational_alg_equiv,
    fun a ha => FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set rational_alg_closure) ha,
    fun g y => AlgEquiv.restrictNormalHom_apply _ _ y⟩

theorem exists_pow_fixes_finite_set (S : Finset rational_alg_closure) (g : RingAut rational_alg_closure) :
    ∃ n ≠ 0, ∀ a ∈ S, (g ^ n) a = a := by
  obtain ⟨L, _, r, hS, hr⟩ := exists_number_field_stable_under_aut S
  refine ⟨Nat.card (L ≃ₐ[ℚ] L), Nat.card_pos.ne', fun a ha => ?_⟩
  have := hr (g ^ Nat.card (L ≃ₐ[ℚ] L)) ⟨a, hS a ha⟩
  rw [map_pow, pow_card_eq_one'] at this
  exact this.symm

end ExplicitBounds_1.torsion_conjecture

namespace ExplicitBounds_1.torsion_conjecture

open NumberField Module IntermediateField

noncomputable def galois_restriction_hom (k : padic_galois_group) :
    number_field_extension_data_1 k →* (rational_alg_closure ≃ₐ[ℚ] rational_alg_closure) where
  toFun g := { g.1 with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem padic_galois_map_injective (k : padic_galois_group) :
    Function.Injective (galois_restriction_hom k) := fun _ _ h =>
  Subtype.ext (RingEquiv.ext fun z => DFunLike.congr_fun h z)

theorem range_eq_fixing_subgroup (k : padic_galois_group) :
    (galois_restriction_hom k).range = k.fixingSubgroup := by
  ext f
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun ⟨g, hg⟩ x hx => hg ▸ g.2 x hx, fun h => ⟨⟨f.toRingEquiv, h⟩, rfl⟩⟩

theorem fixing_subgroup_fixed_field_map {k : padic_galois_group} [NumberField k]
    {N : Subgroup (number_field_extension_data_1 k)} (hN : galois_subgroup_condition N) :
    (fixedField (N.map (galois_restriction_hom k))).fixingSubgroup = N.map
      (galois_restriction_hom k) := by
  have : IsAlgClosure ℚ rational_alg_closure := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ rational_alg_closure := IsAlgClosure.isGalois ℚ rational_alg_closure
  obtain ⟨S, hS⟩ := hN
  have : FiniteDimensional ℚ (adjoin ℚ (S : Set rational_alg_closure)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h1 : (k ⊔ adjoin ℚ (S : Set rational_alg_closure)).fixingSubgroup ≤ N.map (galois_restriction_hom k) := by
    intro f hf
    rw [IntermediateField.mem_fixingSubgroup_iff] at hf
    exact ⟨⟨f.toRingEquiv, fun x hx => hf x (le_sup_left (a := k) hx)⟩,
      hS _ fun z hz => hf z (le_sup_right (a := k) (subset_adjoin ℚ _ hz)), rfl⟩
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨N.map (galois_restriction_hom k),
    Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_mono h1 (IntermediateField.fixingSubgroup_isOpen _))⟩

end ExplicitBounds_1.torsion_conjecture

namespace ExplicitBounds_1.torsion_conjecture

def number_field_valuation_hypothesis : Prop :=
  ∀ (k : padic_galois_group) [NumberField k] (p : ℕ) [Fact p.Prime] (e : rational_alg_closure →+* PadicAlgCl p)
    (z : rational_alg_closure),
    (∀ g : number_field_extension_data_1 k, is_frobenius_lift_1 e 1 g.1 → g.1 z = z) → ∃ w : k, ‖e z‖ = ‖e w‖

end ExplicitBounds_1.torsion_conjecture

namespace ExplicitBounds_1.torsion_conjecture

open NumberField Module IntermediateField

theorem finrank_normal_closure_le_self_pow (k : Type) [Field k] [NumberField k] :
    finrank ℚ (normalClosure ℚ k rational_alg_closure) ≤ finrank ℚ k ^ finrank ℚ k := by
  classical
  have key : ∀ s : Finset (k →ₐ[ℚ] rational_alg_closure),
      finrank ℚ (⨆ f ∈ s, f.fieldRange : padic_galois_group) ≤ finrank ℚ k ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ f ∈ (∅ : Finset (k →ₐ[ℚ] rational_alg_closure)), f.fieldRange : padic_galois_group) = ⊥ by simp]
      simp
    | insert f s hf ih =>
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hf, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm
  have := key Finset.univ
  rw [Finset.card_univ, AlgHom.card] at this
  rwa [show normalClosure ℚ k rational_alg_closure = ⨆ f ∈ (Finset.univ : Finset (k →ₐ[ℚ] rational_alg_closure)),
    f.fieldRange by
    simp [normalClosure_def]]

end ExplicitBounds_1.torsion_conjecture

namespace ExplicitBounds_1.torsion_conjecture

open Filter

theorem mem_of_fixed_by_galois_1 (k : padic_galois_group) {z : rational_alg_closure} (h : ∀ g : number_field_extension_data_1 k,
    g.1 z = z) : z ∈ k := by
  have : IsAlgClosure ℚ rational_alg_closure := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ rational_alg_closure := IsAlgClosure.isGalois ℚ rational_alg_closure
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  intro f hf
  exact h ⟨f.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf⟩

end ExplicitBounds_1.torsion_conjecture
