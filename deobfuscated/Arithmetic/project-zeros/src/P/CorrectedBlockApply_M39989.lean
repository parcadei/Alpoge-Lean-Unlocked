module

public import P.PairingIncrementsNonneg_M34854
public import P.BoundedResidueCoordinatesUnique_M33771
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsUniformTraceBound_M17797

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1.ResidueCoordinates_1

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels com_125.Field ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1

variable {S : rational_scale_bound} {D : Type} [Fintype D] [DecidableEq D]

abbrev padic_differential_extension (S : rational_scale_bound) (D : Type) : Type := mem_of_coordinate_extension D S.weighted_residue_transform × ((j : Fin S.r) → mem_of_coordinate_extension D (S.N (j + 1)))

def integer_coordinate_2 (p : padic_differential_extension S D) (j : ℕ) (c : D) : ℤ :=
  if h0 : j = 0 then (S.Ω : ℤ) * ((p.1 c).val : ℤ)
  else if h : j ≤ S.r then ((p.2 ⟨j - 1, by omega⟩ c).val : ℤ) else 0

def residue_coordinate_projection (p : padic_differential_extension S D) : (j : Fin S.r) → mem_of_coordinate_extension D (S.residue_specialization_index j) := fun j c =>
  ((integer_coordinate_2 p j c / S.P + integer_coordinate_2 p (j + 1) c : ℤ) : ZMod (S.residue_specialization_index j))

theorem terminal_scale_eq : S.N S.r = S.w * S.P ^ (S.r + S.a) := by
  simp only [rational_scale_bound.N, rational_scale_bound.Ω, Nat.sub_self, zero_mul, add_zero]
  ring

def residue_coordinates_3 (p : padic_differential_extension S D) : D → Fin (S.P ^ (S.r + S.a)) := fun c =>
  ⟨(p.2 ⟨S.r - 1, by have := S.one_le_rank; omega⟩ c).val / S.w, by
    refine (Nat.div_lt_iff_lt_mul S.weight_pos_1).2 ?_
    have h1 : (p.2 ⟨S.r - 1, by have := S.one_le_rank; omega⟩ c).val < S.N (S.r - 1 + 1) := ZMod.val_lt _
    have h2 : S.r - 1 + 1 = S.r := by have := S.one_le_rank; omega
    have h3 : S.N (S.r - 1 + 1) = S.w * S.P ^ (S.r + S.a) := by rw [h2, terminal_scale_eq]
    rw [mul_comm]
    exact h1.trans_eq h3⟩

def corrected_block_apply (S : rational_scale_bound) (D : Type) [Fintype D] [DecidableEq D] (p : padic_differential_extension S D) :
    ((j : Fin S.r) → mem_of_coordinate_extension D (S.residue_specialization_index j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a)))) :=
  (residue_coordinate_projection p, Fintype.equivFin _ (residue_coordinates_3 p))

theorem corrected_block_injective : Function.Injective (corrected_block_apply S D) := by
  intro p p' h
  simp only [corrected_block_apply, Prod.mk.injEq] at h
  obtain ⟨hH, hT⟩ := h
  have hT' := (Fintype.equivFin _).injective hT
  have key : ∀ c, ∀ j ≤ S.r, integer_coordinate_2 p j c = integer_coordinate_2 p' j c := by
    intro c
    refine IntegerResidueSets.bounded_residue_coordinates_unique S (fun j => integer_coordinate_2 p j c) (fun j => integer_coordinate_2 p' j c) ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨((p.1 c).val : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _, by simp [integer_coordinate_2]⟩
    · exact ⟨((p'.1 c).val : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _, by simp [integer_coordinate_2]⟩
    · intro j h1 h2
      have hj0 : j ≠ 0 := by omega
      have e : j - 1 + 1 = j := by omega
      simp only [integer_coordinate_2, hj0, h2, dif_neg, dif_pos, not_false_eq_true]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have := ZMod.val_lt (p.2 ⟨j - 1, by omega⟩ c)
      have e2 : S.N (j - 1 + 1) = S.N j := by rw [e]
      exact_mod_cast this.trans_eq e2
    · intro j h1 h2
      have hj0 : j ≠ 0 := by omega
      have e : j - 1 + 1 = j := by omega
      simp only [integer_coordinate_2, hj0, h2, dif_neg, dif_pos, not_false_eq_true]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have := ZMod.val_lt (p'.2 ⟨j - 1, by omega⟩ c)
      have e2 : S.N (j - 1 + 1) = S.N j := by rw [e]
      exact_mod_cast this.trans_eq e2
    · intro j hj
      exact congrFun (congrFun hH ⟨j, hj⟩) c
    · have hr0 : S.r ≠ 0 := by have := S.one_le_rank; omega
      have hq := congrArg Fin.val (congrFun hT' c)
      simp only [residue_coordinates_3] at hq
      simp only [integer_coordinate_2, hr0, le_refl, dif_neg, dif_pos, not_false_eq_true]
      rw [← Int.natCast_div, ← Int.natCast_div, hq]
  refine Prod.ext (funext fun c => ?_) (funext fun i => funext fun c => ?_)
  · have h0 := key c 0 (Nat.zero_le _)
    simp only [integer_coordinate_2, dif_pos] at h0
    have h_mem_2487 : (S.Ω : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne S.Ω
    exact ZMod.val_injective _ (by exact_mod_cast mul_left_cancel₀ h_mem_2487 h0)
  · have h1 := key c (i + 1) (by omega)
    have mul_vec_mem_kernel : (i : ℕ) + 1 ≠ 0 := by omega
    have hir : (i : ℕ) + 1 ≤ S.r := by omega
    simp only [integer_coordinate_2, mul_vec_mem_kernel, hir, dif_neg, dif_pos, not_false_eq_true, Nat.add_sub_cancel] at h1
    exact ZMod.val_injective _ (by exact_mod_cast h1)

theorem card_coordinate_extension : Fintype.card (padic_differential_extension S D) =
    Fintype.card (((j : Fin S.r) → mem_of_coordinate_extension D (S.residue_specialization_index j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a))))) := by
  have hN : ∀ j, S.N j = S.P * S.residue_specialization_index j := GeneratedSubspace.modulus_eq_prime_mul S
  have h0 : ∏ j : Fin S.r, S.N j = S.P ^ S.r * ∏ j : Fin S.r, S.residue_specialization_index j := by
    simp only [hN, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : (∏ j : Fin S.r, S.N j) * S.N S.r = S.N 0 * ∏ j : Fin S.r, S.N (j + 1) := by
    have a := Fin.prod_univ_castSucc (fun j : Fin (S.r + 1) => S.N j)
    have b := Fin.prod_univ_succ (fun j : Fin (S.r + 1) => S.N j)
    simp only [Fin.coe_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ] at a b
    rw [← a, b]
  rw [GeneratedSubspace.count_zero_eq, terminal_scale_eq, h0] at h1
  have hpos : 0 < S.P ^ S.r * S.w := Nat.mul_pos (pow_pos (GeneratedSubspace.pairing_increments_nonneg S) _) S.weight_pos_1
  have hbase : S.weighted_residue_transform * ∏ j : Fin S.r, S.N (j + 1) = (∏ j : Fin S.r, S.residue_specialization_index j) * S.P ^ (S.r + S.a) := by
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc S.P ^ S.r * S.w * (S.weighted_residue_transform * ∏ j : Fin S.r, S.N (j + 1))
        = S.Ω * S.weighted_residue_transform * ∏ j : Fin S.r, S.N (j + 1) := by simp only [rational_scale_bound.Ω]; ring
      _ = S.P ^ S.r * (∏ j : Fin S.r, S.residue_specialization_index j) * (S.w * S.P ^ (S.r + S.a)) := h1.symm
      _ = S.P ^ S.r * S.w * ((∏ j : Fin S.r, S.residue_specialization_index j) * S.P ^ (S.r + S.a)) := by ring
  simp only [padic_differential_extension, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [Finset.prod_const, Finset.card_univ]
  rw [Finset.prod_pow, Finset.prod_pow, ← mul_pow, ← pow_mul, pow_mul, ← mul_pow, hbase]

def residue_coordinate_equiv (S : rational_scale_bound) (D : Type) [Fintype D] [DecidableEq D] :
    padic_differential_extension S D ≃ ((j : Fin S.r) → mem_of_coordinate_extension D (S.residue_specialization_index j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a)))) :=
  Equiv.ofBijective (corrected_block_apply S D) ((Fintype.bijective_iff_injective_and_card _).2 ⟨corrected_block_injective, card_coordinate_extension⟩)

variable (L : invariant_pair_family S D)

theorem uniform_pair : siegel_uniformization_1 fun ω => (L.V ω, L.A ω) := by
  have h1 := uniformization_right (E := fun ω => L.indexed_characteristic_locus ω) (E' := fun ω => (L.V ω, L.A ω, L.U ω)) L.eventually_norm_sub_fderiv_le_second_variable
  have h2 := siegel_uniformization_comp_equiv h1 (Equiv.prodAssoc _ _ _).symm
  exact siegel_uniformization_fst_of_prod_1 (E := fun ω => (L.V ω, L.A ω)) (E' := fun ω => L.U ω) h2

theorem residue_coordinate_equiv_apply (ω : characteristic_locus) : residue_coordinate_equiv S D (L.V ω, L.A ω) =
    ((fun j : Fin S.r => L.H j ω), Fintype.equivFin _ (residue_coordinates_3 (L.V ω, L.A ω))) :=
  rfl

theorem uniform_level_family : siegel_uniformization_1 fun ω (j : Fin S.r) => L.H j ω := by
  have h := siegel_uniformization_comp_equiv (uniform_pair L) (residue_coordinate_equiv S D)
  simp only [residue_coordinate_equiv_apply] at h
  exact siegel_uniformization_fst_of_prod_1 h

theorem siegel_uniformization_of_coloring : ∃ (m : ℕ) (C : characteristic_locus → Fin m),
    siegel_uniformization_1 (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) ∧ observable_relation C (fun ω => (L.V ω, L.A ω)) ∧
      observable_relation (fun ω => (L.V ω, L.A ω)) (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) := by
  have h := siegel_uniformization_comp_equiv (uniform_pair L) (residue_coordinate_equiv S D)
  simp only [residue_coordinate_equiv_apply] at h
  refine ⟨_, fun ω => Fintype.equivFin _ (residue_coordinates_3 (L.V ω, L.A ω)), h,
    observable_relation_comp_1 (fun ω => (L.V ω, L.A ω)) (fun p => Fintype.equivFin _ (residue_coordinates_3 p)), ?_⟩
  intro ω ω' e
  refine (residue_coordinate_equiv S D).injective ?_
  rw [residue_coordinate_equiv_apply, residue_coordinate_equiv_apply]
  exact e

end ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1.ResidueCoordinates_1
