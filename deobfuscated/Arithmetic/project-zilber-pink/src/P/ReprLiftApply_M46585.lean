module
public import P.BasisCoordinatesMod_M45971
public import P.DependsOnPiBiunion_M77145
public import P.ExistsUniformResidueSplit_M65263
public import P.CharacteristicFamilyPostcomp_M47067
public import P.ExistsBoundedIndexSpanningFamily_M22129

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field
open Ari_102 PrimeLocalAnalysis

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace ModularFinsupp

theorem map_basis_lift {m q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (x : mem_of_coordinate_extension D q) :
    ρ (exists_uniform_adjoint_residual_bound b x) = ∑ j, ρ (b j) * (((x j).val : ℤ) : ZMod m) := by
  unfold exists_uniform_adjoint_residual_bound
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

theorem repr_lift_apply {q : ℕ} (b : Module.Basis D ℤ O) (x : mem_of_coordinate_extension D q) (j : D) :
    b.repr (exists_uniform_adjoint_residual_bound b x) j = ((x j).val : ℤ) := by
  unfold exists_uniform_adjoint_residual_bound
  rw [Module.Basis.repr_sum_self]

theorem translate_coordinates_apply {q q' : ℕ} (b : Module.Basis D ℤ O) (x : mem_of_coordinate_extension D q) (y : mem_of_coordinate_extension D q') (v : ℕ) (j : D) :
    translate_coordinates b x (-(v : ℤ) • exists_uniform_adjoint_residual_bound b y) j = x j + ((-(v : ℤ) * ((y j).val : ℤ) : ℤ) : ZMod q) := by
  show x j + ((b.repr (-(v : ℤ) • exists_uniform_adjoint_residual_bound b y) j : ℤ) : ZMod q) = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, repr_lift_apply]

theorem event_measure_reindex {Γ : Type} (g : residue_coordinate_space) {Z : characteristic_locus → Γ} (int_109 : Loc Z) (P : Γ → Prop) :
    thi_100 (fun ω => P (prime_power_lift_condition_reindex g Z ω)) = thi_100 (fun ω => P (Z ω)) :=
  frame_matrix_reindex_eq g (int_109.comp P)

theorem basis_repr_one_mod {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) = 1 := by
  have h := congrArg ρ (b.sum_repr (1 : O))
  rw [map_sum, map_one ρ] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

def basis_residue_pair_sum {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) : (D → ZMod m × ZMod m) →+ ZMod m × ZMod m where
  toFun x := (∑ j, ρ (b j) * (x j).1, ∑ j, ρ (b j) * (x j).2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, Finset.sum_add_distrib, Prod.mk_add_mk]

theorem residue_basis_surjective {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    Function.Surjective (basis_residue_pair_sum b ρ) := by
  intro a
  refine ⟨fun j => (a.1 * ((b.repr (1 : O) j : ℤ) : ZMod m), a.2 * ((b.repr (1 : O) j : ℤ) : ZMod m)), ?_⟩
  have key : ∀ t : ZMod m, ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) = t := by
    intro t
    rw [show ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) =
        t * ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring, basis_repr_one_mod, mul_one]
  exact Prod.ext (key a.1) (key a.2)

end ModularFinsupp

open ModularFinsupp

theorem sqrt_modulus_comparison (b : Module.Basis D ℤ O) [Nonempty D] {q map_polynomial_family_comp k q₀ q' : ℕ} [NeZero q] [NeZero q₀]
    [NeZero q'] (hb : 2 ≤ map_polynomial_family_comp) (hbq : map_polynomial_family_comp ^ 4 ≤ q) (hq₀ : q₀ = Nat.sqrt q * map_polynomial_family_comp) (hq' : q' = q / Nat.sqrt q)
    {L : characteristic_locus → mem_of_coordinate_extension D q} (hL : siegel_uniformization_1 L) :
    ∃ (X : characteristic_locus → mem_of_coordinate_extension D q₀) (Y : characteristic_locus → mem_of_coordinate_extension D q'), siegel_uniformization_1 (exi_114 X Y) ∧
      ∀ (m : ℕ) [NeZero m], m ≤ map_polynomial_family_comp → ∀ ρ : O →+* ZMod m, ∃ E E₀ : characteristic_locus → ZMod m,
        siegel_uniformization_1 (exi_114 E E₀) ∧ Indep E₀ (exi_114 L E) ∧
        thi_100 (fun ω => E ω ≠ ρ (exists_uniform_adjoint_residual_bound b (L ω))) ≤ Fintype.card D * (m : ℝ) / q ∧
        thi_100 (fun ω => E₀ ω ≠ ρ (exists_uniform_adjoint_residual_bound b (Y ω))) ≤ 3 * Fintype.card D * (m : ℝ) / map_polynomial_family_comp ∧
        ∀ v : ℕ, v ≤ k → thi_100 (fun ω => E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          ρ (exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (-(v : ℤ) • exists_uniform_adjoint_residual_bound b (Y ω))))) ≤
            Fintype.card D * (6 * (m : ℝ) + 2 * k) / map_polynomial_family_comp := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty D›
  have h_loc_4062 := (joint_iff_marginals_and_independence (E := fun j ω => L ω j)).1 hL
  obtain ⟨ℓ, h_arg_12439⟩ : ∃ ℓ : characteristic_locus → ZMod q, ℓ = fun ω => L ω j₀ := ⟨_, rfl⟩
  have hℓ : siegel_uniformization_1 ℓ := h_arg_12439 ▸ h_loc_4062.1 j₀
  obtain ⟨X₁, Y₁, h_loc_5549, hE⟩ := exists_uniform_residue_split (k := k) hb hbq hq₀ hq' hℓ
  have hle_121 := fun i : Fin map_polynomial_family_comp => hE (i.val + 1) i.isLt
  choose E E₀ h_loc_24041 using hle_121
  have hX₁ : Loc X₁ := (uniform_pair_iff.1 h_loc_5549).1.1
  have h_loc_480 : Loc Y₁ := (uniform_pair_iff.1 h_loc_5549).2.1.1
  have h_loc_1938 : ∀ i, Loc (E i) := fun i => (uniform_pair_iff.1 (h_loc_24041 i).1).1.1
  have h_loc_15049 : ∀ i, Loc (E₀ i) := fun i => (uniform_pair_iff.1 (h_loc_24041 i).1).2.1.1
  have h_loc_20003 : Loc (exi_114 X₁ (exi_114 Y₁ (fun ω i => exi_114 (E i) (E₀ i) ω))) :=
    hX₁.exi_114 (h_loc_480.exi_114 (Loc.wei_100 fun i => (h_loc_24041 i).1.1))
  obtain ⟨g, h_mem_2548, constantH_1, -⟩ := indep_of_observable_factors (L := fun j ω => L ω j) hL (Z := fun _ : characteristic_locus => ())
    (ResidueSums.indep_const_of_loc hL.1) hℓ h_loc_20003
  have h_le_1248 : joint_observable_condition fun j => prime_power_lift_condition_reindex (g j) (exi_114 X₁ (exi_114 Y₁ (fun ω i => exi_114 (E i) (E₀ i) ω))) :=
    characteristic_family_postcomp constantH_1 (fun _ => Prod.snd)
  refine ⟨fun ω j => prime_power_lift_condition_reindex (g j) X₁ ω, fun ω j => prime_power_lift_condition_reindex (g j) Y₁ ω, ?_, ?_⟩
  · have hT : siegel_uniformization_1 fun ω j => exi_114 (prime_power_lift_condition_reindex (g j) X₁) (prime_power_lift_condition_reindex (g j) Y₁) ω :=
      joint_iff_marginals_and_independence.2 ⟨fun j => h_loc_5549.prime_power_lift_condition_reindex (g j), characteristic_family_postcomp h_le_1248 (fun _ w => (w.1, w.2.1))⟩
    let e : (D → ZMod q₀ × ZMod q') ≃ (D → ZMod q₀) × (D → ZMod q') :=
      { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
        invFun := fun p j => (p.1 j, p.2 j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv hT e
  intro m _ hm ρ
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by have := NeZero.pos m; omega⟩
  obtain ⟨hU, hI, h1, h2, h3⟩ := h_loc_24041 ⟨i, hm⟩
  have h_loc_22416 : joint_observable_condition fun j => exi_114 (prime_power_lift_condition_reindex (g j) (E ⟨i, hm⟩)) (prime_power_lift_condition_reindex (g j) (E₀ ⟨i, hm⟩)) :=
    characteristic_family_postcomp h_le_1248 (fun _ w => w.2.2 ⟨i, hm⟩)
  refine ⟨fun ω => ∑ j, ρ (b j) * prime_power_lift_condition_reindex (g j) (E ⟨i, hm⟩) ω,
    fun ω => ∑ j, ρ (b j) * prime_power_lift_condition_reindex (g j) (E₀ ⟨i, hm⟩) ω, ?_, ?_, ?_, ?_, ?_⟩
  · have hP : siegel_uniformization_1 fun ω j => exi_114 (prime_power_lift_condition_reindex (g j) (E ⟨i, hm⟩)) (prime_power_lift_condition_reindex (g j) (E₀ ⟨i, hm⟩)) ω :=
      joint_iff_marginals_and_independence.2 ⟨fun j => hU.prime_power_lift_condition_reindex (g j), h_loc_22416⟩
    exact hP.comp (prime_condition_of_surjective (basis_residue_pair_sum b ρ) (residue_basis_surjective b ρ))
  · have h_loc_6593 : ∀ j, Indep (prime_power_lift_condition_reindex (g j) (E₀ ⟨i, hm⟩)) (exi_114 (fun ω => L ω j) (prime_power_lift_condition_reindex (g j) (E ⟨i, hm⟩))) := by
      intro j
      have hj : Indep (prime_power_lift_condition_reindex (g j) (E₀ ⟨i, hm⟩)) (exi_114 (prime_power_lift_condition_reindex (g j) ℓ) (prime_power_lift_condition_reindex (g j) (E ⟨i, hm⟩))) := by
        refine (hI.prime_power_lift_condition_reindex (g j)).mono (FiniteMeasureModels.random_variable_relation_refl _) ?_
        intro ω ω' h
        have h' : ((((ℓ ((g j).1.symm ω)).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω)) =
            ((((ℓ ((g j).1.symm ω')).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω')) := h
        have e1 := congrArg Prod.fst h'
        have e2 := congrArg Prod.snd h'
        simp only at e1 e2
        show (ℓ ((g j).1.symm ω), E ⟨i, hm⟩ ((g j).1.symm ω)) = (ℓ ((g j).1.symm ω'), E ⟨i, hm⟩ ((g j).1.symm ω'))
        rw [ZMod.val_injective _ (by exact_mod_cast e1 : (ℓ ((g j).1.symm ω)).val = (ℓ ((g j).1.symm ω')).val), e2]
      rwa [h_mem_2548 j] at hj
    have hAB : joint_observable_condition fun j => exi_114 (prime_power_lift_condition_reindex (g j) (E₀ ⟨i, hm⟩)) (exi_114 (fun ω => L ω j) (prime_power_lift_condition_reindex (g j) (E ⟨i, hm⟩))) :=
      characteristic_family_postcomp constantH_1 (fun _ p => ((p.2.2.2 ⟨i, hm⟩).2, (p.1, (p.2.2.2 ⟨i, hm⟩).1)))
    refine (indep_coordinate_families hAB h_loc_6593).mono ?_ ?_
    · intro ω ω' h
      exact congrArg (fun t : D → ZMod (i + 1) => ∑ j, ρ (b j) * t j) h
    · intro ω ω' h
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (congrArg (fun t : D → ZMod q × ZMod (i + 1) => ∑ j, ρ (b j) * (t j).2) h)
  · calc thi_100 (fun ω => ∑ j, ρ (b j) * prime_power_lift_condition_reindex (g j) (E ⟨i, hm⟩) ω ≠ ρ (exists_uniform_adjoint_residual_bound b (L ω)))
        ≤ thi_100 (fun ω => ∃ j ∈ Finset.univ, prime_power_lift_condition_reindex (g j) (E ⟨i, hm⟩) ω ≠
            (((prime_power_lift_condition_reindex (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) := by
          refine ResidueSums.event_functional_mono fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [map_basis_lift]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc j (Finset.mem_univ j), congrFun (h_mem_2548 j) ω]
      _ ≤ ∑ j, thi_100 (fun ω => prime_power_lift_condition_reindex (g j) (E ⟨i, hm⟩) ω ≠ (((prime_power_lift_condition_reindex (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) :=
          measure_finset_union_le_sum _ _
      _ = ∑ _j : D, thi_100 (fun ω => E ⟨i, hm⟩ ω ≠ derivation_residue_set (i + 1) (PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound ℓ) ω) :=
          Finset.sum_congr rfl fun j _ => event_measure_reindex (g j) ((h_loc_1938 ⟨i, hm⟩).exi_114 hℓ.1)
            (fun p : ZMod (i + 1) × ZMod q => p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, ((i + 1 : ℕ) : ℝ) / q := Finset.sum_le_sum fun _ _ => h1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · calc thi_100 (fun ω => ∑ j, ρ (b j) * prime_power_lift_condition_reindex (g j) (E₀ ⟨i, hm⟩) ω ≠ ρ (exists_uniform_adjoint_residual_bound b (fun j => prime_power_lift_condition_reindex (g j) Y₁ ω)))
        ≤ thi_100 (fun ω => ∃ j ∈ Finset.univ, prime_power_lift_condition_reindex (g j) (E₀ ⟨i, hm⟩) ω ≠
            (((prime_power_lift_condition_reindex (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) := by
          refine ResidueSums.event_functional_mono fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [map_basis_lift]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc j (Finset.mem_univ j)]
      _ ≤ ∑ j, thi_100 (fun ω => prime_power_lift_condition_reindex (g j) (E₀ ⟨i, hm⟩) ω ≠ (((prime_power_lift_condition_reindex (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) :=
          measure_finset_union_le_sum _ _
      _ = ∑ _j : D, thi_100 (fun ω => E₀ ⟨i, hm⟩ ω ≠ derivation_residue_set (i + 1) (PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound Y₁) ω) :=
          Finset.sum_congr rfl fun j _ => event_measure_reindex (g j) ((h_loc_15049 ⟨i, hm⟩).exi_114 h_loc_480)
            (fun p : ZMod (i + 1) × ZMod q' => p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, 3 * ((i + 1 : ℕ) : ℝ) / map_polynomial_family_comp := Finset.sum_le_sum fun _ _ => h2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · intro v wed_100
    calc thi_100 (fun ω => ∑ j, ρ (b j) * prime_power_lift_condition_reindex (g j) (E ⟨i, hm⟩) ω -
          ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * ∑ j, ρ (b j) * prime_power_lift_condition_reindex (g j) (E₀ ⟨i, hm⟩) ω ≠
          ρ (exists_uniform_adjoint_residual_bound b (translate_coordinates b (fun j => prime_power_lift_condition_reindex (g j) X₁ ω) (-(v : ℤ) • exists_uniform_adjoint_residual_bound b (fun j => prime_power_lift_condition_reindex (g j) Y₁ ω)))))
        ≤ thi_100 (fun ω => ∃ j ∈ Finset.univ, prime_power_lift_condition_reindex (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * prime_power_lift_condition_reindex (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((prime_power_lift_condition_reindex (g j) X₁ ω + ((-(v : ℤ) * ((prime_power_lift_condition_reindex (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) := by
          refine ResidueSums.event_functional_mono fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [map_basis_lift]
          simp only [translate_coordinates_apply]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          linear_combination ρ (b j) * hc j (Finset.mem_univ j)
      _ ≤ ∑ j, thi_100 (fun ω => prime_power_lift_condition_reindex (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * prime_power_lift_condition_reindex (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((prime_power_lift_condition_reindex (g j) X₁ ω + ((-(v : ℤ) * ((prime_power_lift_condition_reindex (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) :=
          measure_finset_union_le_sum _ _
      _ = ∑ _j : D, thi_100 (fun ω => E ⟨i, hm⟩ ω - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * E₀ ⟨i, hm⟩ ω ≠
            derivation_residue_set (i + 1) (PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X₁ fun ω' => -(v : ℤ) * PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound Y₁ ω')) ω) :=
          Finset.sum_congr rfl fun j _ => event_measure_reindex (g j) ((h_loc_1938 ⟨i, hm⟩).exi_114 ((h_loc_15049 ⟨i, hm⟩).exi_114 (hX₁.exi_114 h_loc_480)))
            (fun p : ZMod (i + 1) × ZMod (i + 1) × ZMod q₀ × ZMod q' => p.1 - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * p.2.1 ≠
              ((((p.2.2.1 + ((-(v : ℤ) * ((p.2.2.2.val : ℤ)) : ℤ) : ZMod q₀)).val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, (6 * ((i + 1 : ℕ) : ℝ) + 2 * k) / map_polynomial_family_comp := Finset.sum_le_sum fun _ _ => h3 v wed_100
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end com_125.Field
