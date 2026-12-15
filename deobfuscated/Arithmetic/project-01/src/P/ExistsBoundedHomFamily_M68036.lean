import P.ComplexUniformization_M01729
import P.ExistsFinsetCoveringComplexRoots_M60084
import P.ExistsLocalUniformCrt_M81176
import P.ComputableTowerConstant_M48566
import P.PolynomialRelationOfIndependentSubfami_M74715

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField Module Height IdealMatrices
open scoped IntermediateField

def factorial_two_pow_mul_self (n : ℕ) : ℕ := (2 ^ n).factorial * n

def hom_family_extension_degree_bound (n : ℕ) : ℕ := factorial_two_pow_mul_self n + (n.factorial ^ ((factorial_two_pow_mul_self n ^ factorial_two_pow_mul_self n + 1) *
  (2 * (factorial_two_pow_mul_self n ^ factorial_two_pow_mul_self n) ^ 2)) * 2 ^ factorial_two_pow_mul_self n + 2) ^ factorial_two_pow_mul_self n

variable {n : ℕ} {K : Equ_100} [NumberField K] {G : Type} [Monoid G] [Fintype G] {ρ : compatible_group_actions K →* G}

theorem exists_bounded_degree_extension (hK : finrank ℚ K ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset Alg_100, ∀ s : compatible_group_actions K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) :
    ∃ (L : Equ_100) (_ : NumberField L), finrank ℚ L ≤ factorial_two_pow_mul_self n ∧ ∀ s : compatible_group_actions K, (∀ z ∈ L, s.1 z = z) ↔ ρ s = 1 := by
  classical
  let w : compatible_group_actions K →* AddMonoid.End (G → ZMod 2) :=
    { toFun := fun s => (LinearMap.funLeft ℤ (ZMod 2) (· * ρ s)).toAddMonoidHom
      map_one' := AddMonoidHom.ext fun y => funext fun x => congrArg y (by simp)
      map_mul' := fun s t => AddMonoidHom.ext fun y => funext fun x => congrArg y (by simp [mul_assoc]) }
  have one (s : compatible_group_actions K) (e : ρ s = 1) (y : G → ZMod 2) : w s y = y :=
    funext fun x => congrArg y (by simp [e])
  obtain ⟨Z, int_109⟩ := h
  obtain ⟨L, _, -, d, k⟩ := torsion_action_of_finite_stabilizer (K := K) w (N := 0) (c := 2 ^ n) (Set.toFinite _)
    ((Set.ncard_le_card _).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
      exact Nat.pow_le_pow_right two_pos hG)) ⟨Z, fun s e y _ => one s (int_109 s e) y⟩
  refine ⟨L, inferInstance, d.trans (Nat.mul_le_mul_left _ hK), fun s => (k s).trans
    ⟨fun e => by_contra fun o => ?_, fun e y _ => one s e y⟩⟩
  have : (Pi.single 1 1 : G → ZMod 2) (1 * ρ s) = (Pi.single 1 1 : G → ZMod 2) 1 :=
    congrFun (e (Pi.single 1 1) (zero_smul _ _)) 1
  rw [one_mul, Pi.single_eq_of_ne o, Pi.single_eq_same] at this
  exact zero_ne_one this

theorem eventual_tagged_matrix_preservation (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset Alg_100, ∀ s : compatible_group_actions K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1)
    (u : ∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w) (s : compatible_group_actions K), n < E.p → padic_automorphism_condition E.e 1 s.1 → ρ s = 1) :
    ∃ (L : Equ_100) (_ : NumberField L) (a : L), finrank ℚ L ≤ hom_family_extension_degree_bound n ∧ mulHeight₁ a ≤ hom_family_extension_degree_bound n ∧
      ∀ s t : compatible_group_actions K, s.1 a = t.1 a → ρ s = ρ t := by
  obtain ⟨L, _, d, k⟩ := exists_bounded_degree_extension hK.1 hG h
  have D := discriminant_le_prime_product_pow d n.factorial_ne_zero fun p hp m => hp.dvd_factorial.2 (not_lt.1 fun l => by
    have := Fact.mk hp
    refine not_dvd_discr_of_trivial_inertia (K := K) (fun o => ?_) (fun w hw g ⟨E, e⟩ => (k g).2 (u w E g ?_ e)) m
    · exact (l.trans_le ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) o).trans hK.2)).false
    · have := (E.above _).1 hw
      rw [Int.cast_natCast, show (((p : 𝓞 K) : K) : Alg_100) = p by simp, map_natCast, int_106.Int_102.norm_nat_cast_lt_one_iff_dvd] at this
      rwa [(Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 this])
  obtain ⟨a, i, g, c⟩ := ind_102.IntegralExtension_3.prime_ideal_of_principal_kernel d D
  refine ⟨L, inferInstance, a, d.trans (Nat.le_add_right _ _),
    (ind_102.mul_height_le_pow_finrank_1 i (by exact_mod_cast Nat.succ_pos _) c).trans ?_, fun s t e => ?_⟩
  · exact_mod_cast (Nat.pow_le_pow_right (Nat.succ_pos _) d).trans (Nat.le_add_left _ _)
  have : ((t⁻¹ * s).1.toRingHom.comp (algebraMap L Alg_100)).toRatAlgHom = (algebraMap L Alg_100).toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), g]
      rfl
    · rintro _ rfl
      exact (t.1.symm_apply_eq).2 e
  rw [← mul_inv_cancel_left t s, map_mul, (k (t⁻¹ * s)).1 fun z m => DFunLike.congr_fun this ⟨z, m⟩, mul_one]

theorem exists_bounded_hom_family : computable_bound_for_finite_monoid_homs := by
  classical
  obtain ⟨W, hW, e⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, int_106.val_166.computable_list_sum_3 (int_106.val_166.map computable_integer_tuple_list (int_106.val_166.tuple_height .snd)), fun _ => rfl⟩
  have hD : Computable factorial_two_pow_mul_self := by
    unfold factorial_two_pow_mul_self
    fun_prop
  have hH : Computable hom_family_extension_degree_bound := by
    unfold hom_family_extension_degree_bound
    fun_prop
  refine ⟨fun n => W (hom_family_extension_degree_bound n) * n ^ W (hom_family_extension_degree_bound n), by fun_prop, fun n K _ G _ _ hK hG => ?_⟩
  obtain ⟨Z, c, m⟩ := exists_finset_covering_complex_roots (integer_tuple_list ((hom_family_extension_degree_bound n * hom_family_extension_degree_bound n) ^ hom_family_extension_degree_bound n *
    2 ^ hom_family_extension_degree_bound n * hom_family_extension_degree_bound n ^ hom_family_extension_degree_bound n) (hom_family_extension_degree_bound n + 1))
  rw [← e] at c
  let ι : Alg_100 →+* ℂ := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : compatible_group_actions K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : compatible_group_actions K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := eventual_tagged_matrix_preservation hK hG h u
  have mem (s : compatible_group_actions K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ := exists_bounded_integer_relation_1 (ι.comp (s.1.toRingHom.comp (algebraMap L Alg_100))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : compatible_group_actions K, ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : compatible_group_actions K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, h_le_817⟩ := q' s
  rw [z₂, h_le_817, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι (s.1 b')).trans z₃))]

end NumberFieldEmbeddings_1
