module
public import P.RepresentationSumOperator_M78556
public import P.ExistsGramFormOfSmoothCoordinates_M55338

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open AbcStatement_1 Corollaries_1 Matrix
open scoped MatrixGroups Classical

namespace weierstrass_integrality_bound

variable {p : ℕ} [Fact p.Prime]

theorem sum_subgroup_mul_right {M : Type*} [AddCommMonoid M] {H : Subgroup SL(2, ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ H) (h : SL(2, ZMod p) → M) :
    ∑ n ∈ Finset.univ.filter (· ∈ H), h (n * g) = ∑ n ∈ Finset.univ.filter (· ∈ H), h n :=
  Finset.sum_nbij' (fun n => n * g) (fun n => n * g⁻¹)
    (fun _ hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
                    exact H.mul_mem hn hg)
    (fun _ hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
                    exact H.mul_mem hn (H.inv_mem hg))
    (fun n _ => by simp [mul_assoc]) (fun n _ => by simp [mul_assoc]) (fun _ _ => rfl)

end weierstrass_integrality_bound

open cyclotomic_weierstrass_value_realization weierstrass_integrality_bound in
theorem surjective_mod_prime_integrality_bound : w_arith.Variants_1.is_surjective_mod_prime.weierstrass_integrality_bound := by
  intro F _ _ p _ ρ H ι f ζ hW hζ hσ
  have hprim : IsPrimitiveRoot ζ p := primitive_root_of_std_add_char ι ζ hζ
  set K := IntermediateField.adjoin F {ζ} with h_loc_10744
  choose c h_le_8713 hc using exists_gram_form_of_smooth_coordinates (F := F) ι ζ hζ ρ hW
  let Z : ((Fin 3 → ZMod p) → AlgebraicClosure F) → (Fin 3 → ZMod p) → AlgebraicClosure F :=
    fun h x => ∑ m ∈ Finset.univ.filter (· ∈ H), ∑ y, (∏ i, c m (x i) (y i)) * h y
  have int_109 : ∀ h x, ι (Z h x) =
      ∑ m ∈ Finset.univ.filter (· ∈ H), tensor_action_1 ρ m (fun y => ι (h y)) x := by
    intro h x
    simp only [Z, tensor_action_1, map_sum, map_mul, map_prod, hc]
  have hfix : ∀ σ ∈ K.fixingSubgroup, ∀ x, σ (Z f x) = Z f x := by
    intro σ h_loc_20373 x
    have h_cont_80 : ∀ a ∈ K, σ a = a := fun a ha =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp h_loc_20373 a ha
    obtain ⟨g, h_loc_10879, hfg⟩ := hσ σ (h_cont_80 ζ (IntermediateField.mem_adjoin_simple_self F ζ))
    have h_loc_12784 : σ (Z f x) = Z (fun y => σ (f y)) x := by
      simp only [Z, map_sum, map_mul, map_prod]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
      congr 1
      exact Finset.prod_congr rfl fun i _ => h_cont_80 _ (h_le_8713 _ _ _)
    apply ι.injective
    rw [h_loc_12784, int_109, int_109]
    simp_rw [hfg]
    rw [show (fun y => tensor_action_1 ρ g (fun y => ι (f y)) y) = tensor_action_1 ρ g (fun y => ι (f y)) from rfl]
    simp_rw [tensor_action_mul_2]
    exact sum_subgroup_mul_right h_loc_10879 (fun m => tensor_action_1 ρ m (fun y => ι (f y)) x)
  have hmem : ∀ x, Z f x ∈ K := by
    intro x
    rw [← InfiniteGalois.fixedField_fixingSubgroup K]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ' => hfix σ hσ' x
  have : FiniteDimensional F K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  refine ⟨K, inferInstance, NumberField.of_module_finite F K, inferInstance,
    ι.comp (algebraMap K (AlgebraicClosure F)), fun x => ⟨Z f x, hmem x⟩,
    hprim.intermediateField_adjoin_isCyclotomicExtension F, fun a => rfl, fun x => ?_⟩
  show ι (Z f x) = _
  rw [int_109]
  simp only [representation_sum_operator, Finset.sum_apply]

end w_arith.Variants_1.is_surjective_mod_prime
