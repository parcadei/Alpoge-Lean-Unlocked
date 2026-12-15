import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.IntegralDifferentialTensorLattice_M98769
import P.IdealSetUnitSubgroup_M98714
import P.MemCongruenceSubgroupIff_M45720
import P.PositiveOfFiniteInvariant_M51370

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace ScaleSeparationBounds

open NumberField NumberField.InfinitePlace FiniteGroupCounting_1

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem mem_prime_congruence_zero_iff (F : Type) [Field F] [NumberField F] (p : Ideal (𝓞 F))
    [p.IsPrime] (a : Fˣ) :
    a ∈ prime_congruence_subgroup F p 0 ↔ ∃ x y : 𝓞 F, x ∉ p ∧ y ∉ p ∧ (a : F) * (y : F) = (x : F) := by
  rw [mem_congruence_subgroup_iff]
  simp

private theorem coe_gal_restrict (σ : Gal(M/K)) (y : 𝓞 M) :
    ((galRestrict (𝓞 K) K M (𝓞 M) σ y : 𝓞 M) : M) = σ (y : M) :=
  algebraMap_galRestrict_apply (𝓞 K) σ y

private theorem comap_maximal_and_under_eq (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).IsMaximal ∧
      (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).under (𝓞 K) = Q.under (𝓞 K) := by
  refine ⟨Ideal.comap_isMaximal_of_surjective _ (galRestrict (𝓞 K) K M (𝓞 M) σ).surjective, ?_⟩
  ext c
  simp [Ideal.under, Ideal.mem_comap]

theorem galois_units_stable (σ : Gal(M/K)) : ∀ x ∈ galois_unit_subgroup M, galois_units_hom K M σ x ∈ galois_unit_subgroup M := by
  rintro x ⟨u, rfl⟩
  refine ⟨Units.map ((galRestrict (𝓞 K) K M (𝓞 M) σ : 𝓞 M ≃ₐ[𝓞 K] 𝓞 M) : 𝓞 M →* 𝓞 M) u, ?_⟩
  ext
  simp [galois_units_hom, coe_gal_restrict]

theorem galois_maps_ideal_set (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    ∀ x ∈ ideal_set_unit_subgroup K M S, galois_units_hom K M σ x ∈ ideal_set_unit_subgroup K M S := by
  intro x hx
  simp only [ideal_set_unit_subgroup, Subgroup.mem_iInf] at hx ⊢
  rintro Q ⟨h_monic_31, h_lt_508⟩
  obtain ⟨h1, h2⟩ := comap_maximal_and_under_eq σ Q h_monic_31
  have hx' := hx _ ⟨h1, h2 ▸ h_lt_508⟩
  have := h_monic_31.isPrime
  have := h1.isPrime
  rw [mem_prime_congruence_zero_iff] at hx' ⊢
  obtain ⟨a, b, ha, hb, hab⟩ := hx'
  refine ⟨galRestrict (𝓞 K) K M (𝓞 M) σ a, galRestrict (𝓞 K) K M (𝓞 M) σ b, ha, hb, ?_⟩
  rw [coe_gal_restrict, coe_gal_restrict, ← hab]
  simp [galois_units_hom]

theorem galois_units_le_ideal_units (S : Finset (Ideal (𝓞 K))) : galois_unit_subgroup M ≤ ideal_set_unit_subgroup K M S := by
  rintro x ⟨u, rfl⟩
  simp only [ideal_set_unit_subgroup, Subgroup.mem_iInf]
  rintro Q ⟨h_monic_31, -⟩
  have := h_monic_31.isPrime
  rw [mem_prime_congruence_zero_iff]
  refine ⟨u, 1, fun h => h_monic_31.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit),
    fun h => h_monic_31.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
  simp

private theorem norm_not_mem_of_conjugates (q : Ideal (𝓞 K)) (Q₀ : Ideal (𝓞 M)) (h_monic_37 : Q₀.IsMaximal)
    (h_loc_16113 : Q₀.under (𝓞 K) = q) (c : 𝓞 M)
    (hc : ∀ σ : Gal(M/K), c ∉ Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) :
    RingOfIntegers.norm K c ∉ q := by
  intro hn
  have := h_monic_37.isPrime
  have hmem : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) ∈ Q₀ := by
    rw [← h_loc_16113] at hn
    exact hn
  have heq : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) =
      ∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c := by
    apply RingOfIntegers.coe_injective
    refine (RingOfIntegers.coe_algebraMap_norm K c).trans ?_
    rw [Algebra.norm_eq_prod_automorphisms]
    change _ = algebraMap (𝓞 M) M (∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c)
    rw [map_prod]
    exact Finset.prod_congr rfl fun σ _ => (coe_gal_restrict σ c).symm
  rw [heq] at hmem
  obtain ⟨σ, -, hσ⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  exact hc σ hσ

theorem norm_mem_s_units (S : Finset (Ideal (𝓞 K))) (x : Mˣ) (hx : x ∈ ideal_set_unit_subgroup K M S) :
    Units.map (Algebra.norm K : M →* K) x ∈ s_unit_subgroup K S := by
  simp only [ideal_set_unit_subgroup, Subgroup.mem_iInf] at hx
  simp only [s_unit_subgroup, Subgroup.mem_iInf]
  rintro q ⟨hqm, h_mem_1460⟩
  have := hqm.isPrime
  rw [mem_prime_congruence_zero_iff]
  have exists_det_difference_representation : RingHom.ker (algebraMap (𝓞 K) (𝓞 M)) ≤ q := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 K) (𝓞 M))).mp
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact bot_le
  obtain ⟨Q₀, h_arg_3479, h_loc_16113⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral q exists_det_difference_representation
  set f : Gal(M/K) → Ideal (𝓞 M) := fun σ => Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ) with hf
  have hfm : ∀ σ, (f σ).IsMaximal := fun σ => (comap_maximal_and_under_eq σ Q₀ h_arg_3479).1
  have hxf : ∀ σ, ∃ u v : 𝓞 M, u ∉ f σ ∧ v ∉ f σ ∧ (x : M) * (v : M) = (u : M) := by
    intro σ
    have := (hfm σ).isPrime
    have h := hx (f σ) ⟨hfm σ, by rw [(comap_maximal_and_under_eq σ Q₀ h_arg_3479).2, h_loc_16113]; exact h_mem_1460⟩
    rwa [mem_prime_congruence_zero_iff] at h
  let I : Ideal (𝓞 M) :=
    { carrier := {b | ∃ c : 𝓞 M, (b : M) * (x : M) = (c : M)}
      add_mem' := by
        rintro b₁ b₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
        exact ⟨c₁ + c₂, by push_cast; rw [add_mul, h₁, h₂]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c b ⟨c₁, h₁⟩
        exact ⟨c * c₁, by simp only [smul_eq_mul]; push_cast; rw [mul_assoc, h₁]⟩ }
  have hnot : ¬ ((I : Set (𝓞 M)) ⊆ ⋃ σ ∈ (↑(Finset.univ : Finset Gal(M/K)) : Set Gal(M/K)), f σ) := by
    rw [Ideal.subset_union_prime 1 1 (fun σ _ _ _ => (hfm σ).isPrime)]
    rintro ⟨σ, -, hσ⟩
    obtain ⟨u, v, -, wed_100, huv⟩ := hxf σ
    exact wed_100 (hσ ⟨u, by rw [mul_comm]; exact huv⟩)
  rw [Set.not_subset] at hnot
  obtain ⟨b, ⟨a, hab⟩, hb⟩ := hnot
  simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, SetLike.mem_coe,
    not_exists] at hb
  have ha : ∀ σ, a ∉ f σ := by
    intro σ h_le_1893
    have := (hfm σ).isPrime
    obtain ⟨u, v, hu, wed_100, huv⟩ := hxf σ
    have hbu : b * u = a * v := by
      have e : ((b * u : 𝓞 M) : M) = ((a * v : 𝓞 M) : M) := by
        change algebraMap (𝓞 M) M (b * u) = algebraMap (𝓞 M) M (a * v)
        rw [map_mul, map_mul]
        linear_combination (-(b : M)) * huv + (v : M) * hab
      exact RingOfIntegers.coe_injective e
    have : b * u ∈ f σ := hbu ▸ Ideal.mul_mem_right _ _ h_le_1893
    rcases (hfm σ).isPrime.mem_or_mem this with h | h
    · exact hb σ h
    · exact hu h
  refine ⟨RingOfIntegers.norm K a, RingOfIntegers.norm K b, norm_not_mem_of_conjugates q Q₀ h_arg_3479 h_loc_16113 a ha,
    norm_not_mem_of_conjugates q Q₀ h_arg_3479 h_loc_16113 b hb, ?_⟩
  simp only [Units.coe_map, MonoidHom.coe_coe, RingOfIntegers.coe_norm]
  rw [← map_mul, mul_comm, hab]

theorem norm_mem_unit_filtration (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) (x : Mˣ) :
    Units.map (Algebra.norm K : M →* K) x ∈ congruence_units K M S k := by
  refine Subgroup.mem_inf.2 ⟨Subgroup.subset_closure fun v wed_100 => ?_, ?_⟩
  · simpa using real_embedding_norm_pos (x : M) x.ne_zero v wed_100
  · simp only [Subgroup.mem_iInf]
    intro p _
    exact Subgroup.mem_sup_right ⟨x, rfl⟩

end ScaleSeparationBounds

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
