module
public import P.PadicComplexValuationIdealIsPrime_M57387
public import P.IndexedSubmoduleConditionInf_M97714
public import P.MapSmulLe_M02932
public import P.KerMaximalAndLiesOver_M07723

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem card_places_le_prime_ideal_index (P : Nat.Primes) (s : Finset (PadicComplexValuation L)) (hs : ∀ p ∈ s, p.1.P = P)
    (𝔓 : Ideal (𝓞 L)) : (s.filter (fun p => p.1.pol_102 = 𝔓)).card ≤ prime_ideal_index L P 𝔓 := by
  classical
  rcases (s.filter (fun p => p.1.pol_102 = 𝔓)).eq_empty_or_nonempty with he | ⟨⟨⟨P₀, ι₀⟩, hg₀⟩, hp₀⟩
  · rw [he]
    exact Nat.zero_le _
  rw [Finset.mem_filter] at hp₀
  obtain ⟨h_arg_7043, hk⟩ := hp₀
  have hP₀ : P₀ = P := hs _ h_arg_7043
  subst hP₀
  change RingHom.ker ι₀ = 𝔓 at hk
  subst hk
  haveI : Fact (P₀ : ℕ).Prime := ⟨P₀.2⟩
  let g : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) → Pair (𝓞 L) := fun i =>
    ⟨P₀, (iterateFrobenius (prime_field_alg_closure P₀) (P₀ : ℕ) i).comp ι₀⟩
  have h1 : (s.filter (fun p => p.1.pol_102 = RingHom.ker ι₀)).card ≤ (Finset.univ.image g).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
    · intro p hp
      rcases p with ⟨⟨P', ι⟩, hg⟩
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hps, hk'⟩ := hp
      have hP' : P' = P₀ := hs _ hps
      subst hP'
      change RingHom.ker ι = RingHom.ker ι₀ at hk'
      have hm : ι ∈ {ι' : 𝓞 L →+* AlgebraicClosure (ZMod (P' : ℕ)) | RingHom.ker ι' = RingHom.ker ι₀} := hk'
      rw [range_iterate_frobenius (P' : ℕ) ι₀] at hm
      obtain ⟨i, hi⟩ := hm
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, congrArg (Pair.mk P') hi⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
  have h2 : (Finset.univ.image g).card ≤ (RingHom.ker ι₀).inertiaDeg ℤ :=
    Finset.card_image_le.trans (by simp)
  obtain ⟨hmax, hlo⟩ := ker_maximal_and_lies_over (L := L) (P₀ : ℕ) ι₀
  have h3 : prime_ideal_index L P₀ (RingHom.ker ι₀) = (RingHom.ker ι₀).inertiaDeg ℤ := by
    unfold prime_ideal_index
    rw [← Ideal.natAbs_pow_inertiaDeg ((P₀ : ℕ) : ℤ) (RingHom.ker ι₀), Int.natAbs_natCast,
      Nat.log_pow P₀.2.one_lt]
  rw [h3]
  exact h1.trans h2

theorem prime_cast_mem_place_ideal (P : Nat.Primes) (p : PadicComplexValuation L) (hp : p.1.P = P) : ((P : ℕ) : 𝓞 L) ∈ p.1.pol_102 := by
  rcases p with ⟨⟨P', ι⟩, hg⟩
  change P' = P at hp
  subst hp
  exact prime_mem_ker ι

theorem place_relation_eq_local_relation (p : PadicComplexValuation L) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    (prime_ideal_index L p.1.P p.1.pol_102 : ℝ≥0∞) * (h.valuation_prime_model p).local_component_lifting t S =
      (h.A.pl p.1.P).T.rel (h.A.disjoint_average_norm_dist_bounds p.1.P (h.e κ' (S.map (toF t))) ⊓ (h.padic_prime_witness p).u κ')
        (block_matrix_image (h.A.pl p.1.P).T h.ω t (h.A.disjoint_average_norm_dist_bounds p.1.P (h.e κ S)) ⊓ (h.padic_prime_witness p).u κ') := by
  classical
  have hT : (h.A.pl p.1.P).T.matrix_measure_condition p.1.P := h.matrix_measure_at_prime p.1.P
  have hB := (h.A.prime_congruence_1 p.1.P (h.e κ S)).1
  have hBs := h.prime_local_condition_1 p.1.P S
  have key : (h.valuation_prime_model p).local_component_lifting t S = (h.padic_prime_witness p).prime_ideal_data.T'.rel (h.transport_subspace p (h.padic_prime_witness p).prime_ideal_data (S.map (toF t)))
      ((h.padic_prime_witness p).prime_ideal_data.iso κ' ((((h.padic_prime_witness p).prime_ideal_data.iso κ).symm (h.transport_subspace p (h.padic_prime_witness p).prime_ideal_data S)).map t)) := rfl
  rw [key, ← (h.padic_prime_witness p).prime_ideal_data.rel_map_eq_smul, (h.padic_prime_witness p).prime_ideal_data.matrix_action,
    h.adic_sequence_congruence p (h.padic_prime_witness p).prime_ideal_data (h.padic_prime_witness p).ε (h.padic_prime_witness p).hε (h.padic_prime_witness p).congruent_one_pow (h.padic_prime_witness p).hε0
      (h.padic_prime_witness p).hu (h.padic_prime_witness p).hu' (h.padic_prime_witness p).hcard,
    h.adic_sequence_congruence p (h.padic_prime_witness p).prime_ideal_data (h.padic_prime_witness p).ε (h.padic_prime_witness p).hε (h.padic_prime_witness p).congruent_one_pow (h.padic_prime_witness p).hε0
      (h.padic_prime_witness p).hu (h.padic_prime_witness p).hu' (h.padic_prime_witness p).hcard,
    compatible_family_matrix_transform _ _ hT (h.padic_prime_witness p).hε (h.padic_prime_witness p).hu (h.padic_prime_witness p).hu' t _ hB.1 hBs hB.2.1]

open Classical in
def prime_approximation_sequence (P : Nat.Primes) (hP : Num_100 L P) (𝔓 : Ideal (𝓞 L)) : ℕ → 𝓞 L :=
  if h_prime_20 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 then
    haveI := h_prime_20.1
    (h.prime_ideal_approximation hP 𝔓 h_prime_20.2).ε
  else fun _ => 0

open Classical in
def prime_ideal_submodule_family (P : Nat.Primes) (hP : Num_100 L P) (𝔓 : Ideal (𝓞 L)) :
    ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D) :=
  if h_prime_20 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 then
    haveI := h_prime_20.1
    (h.prime_ideal_approximation hP 𝔓 h_prime_20.2).u
  else fun (κ : Type) [Fintype κ] => (h.A.pl P).T.o.pow (κ × h.D)

theorem prime_ideal_approximation_spec (P : Nat.Primes) (hP : Num_100 L P) (𝔓 : Ideal (𝓞 L))
    (h_prime_20 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    adic_sequence_condition P (h.prime_approximation_sequence P hP 𝔓) ∧ (∀ N : ℕ, h.prime_approximation_sequence P hP 𝔓 N - 1 ∈ 𝔓 ^ N) ∧
      (∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 →
        h.prime_approximation_sequence P hP 𝔓 N ∈ 𝔔 ^ N) ∧
      subobject_family_compatible (h.A.pl P).T h.ω (h.prime_approximation_sequence P hP 𝔓) (h.prime_ideal_submodule_family P hP 𝔓) := by
  haveI := h_prime_20.1
  unfold prime_approximation_sequence prime_ideal_submodule_family
  rw [dif_pos h_prime_20, dif_pos h_prime_20]
  exact ⟨(h.prime_ideal_approximation hP 𝔓 h_prime_20.2).hε, (h.prime_ideal_approximation hP 𝔓 h_prime_20.2).congruent_one_pow, (h.prime_ideal_approximation hP 𝔓 h_prime_20.2).hε0,
    (h.prime_ideal_approximation hP 𝔓 h_prime_20.2).hu⟩

theorem prime_ideal_index_mul_local_bound (P : Nat.Primes) (hP : Num_100 L P) (𝔓 : Ideal (𝓞 L)) (p : PadicComplexValuation L) (hp : p.1.P = P)
    (hk : p.1.pol_102 = 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (prime_ideal_index L P 𝔓 : ℝ≥0∞) * (h.valuation_prime_model p).local_component_lifting t S =
      (h.A.pl P).T.rel (h.A.disjoint_average_norm_dist_bounds P (h.e κ' (S.map (toF t))) ⊓ h.prime_ideal_submodule_family P hP 𝔓 κ')
        (block_matrix_image (h.A.pl P).T h.ω t (h.A.disjoint_average_norm_dist_bounds P (h.e κ S)) ⊓ h.prime_ideal_submodule_family P hP 𝔓 κ') := by
  rcases p with ⟨⟨P', ι⟩, hg⟩
  change P' = P at hp
  subst hp
  change RingHom.ker ι = 𝔓 at hk
  subst hk
  refine (h.place_relation_eq_local_relation ⟨⟨P', ι⟩, hg⟩ t S).trans ?_
  have h_prime_20 : (RingHom.ker ι).IsPrime ∧ ((P' : ℕ) : 𝓞 L) ∈ RingHom.ker ι :=
    ⟨RingHom.ker_isPrime ι, prime_mem_ker ι⟩
  unfold prime_ideal_submodule_family
  rw [dif_pos h_prime_20]
  rfl

theorem local_lifting_le_matrix_error (P : Nat.Primes) (s : Finset (PadicComplexValuation L)) (hs : ∀ p ∈ s, p.1.P = P) {κ κ' : Type}
    [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ∑ p ∈ s, (h.valuation_prime_model p).local_component_lifting t S ≤ h.A.local_matrix_error P (derivation_frame_base_change h.ω t) (h.e κ S) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have hP : Num_100 L P := hs p₀ hp₀ ▸ p₀.2
  have hT : (h.A.pl P).T.matrix_measure_condition P := h.matrix_measure_at_prime P
  have hB := (h.A.prime_congruence_1 P (h.e κ S)).1
  have hBs := h.prime_local_condition_1 P S
  have hX := (h.A.prime_congruence_1 P (h.e κ' (S.map (toF t)))).1
  have hXs := h.prime_local_condition_1 P (S.map (toF t))
  have hY : block_matrix_image (h.A.pl P).T h.ω t (h.A.disjoint_average_norm_dist_bounds P (h.e κ S)) ∈ (h.A.pl P).T.C (κ' × h.D) :=
    (h.A.pl P).T.matrix_mem_1 _ _ hB.1
  have h_mem_1290 := indexed_submodule_block_image t hBs
  have h_loc_9511 : block_matrix_image (h.A.pl P).T h.ω t (h.A.disjoint_average_norm_dist_bounds P (h.e κ S)) ≤ (h.A.pl P).T.o.pow (κ' × h.D) :=
    (int_102.Sub.map_monomial_1 _ hB.2.1).trans (map_power_le_power _)
  have key : h.A.local_matrix_error P (derivation_frame_base_change h.ω t) (h.e κ S) = (h.A.pl P).T.rel
      (h.A.disjoint_average_norm_dist_bounds P (h.e κ' (S.map (toF t)))) (block_matrix_image (h.A.pl P).T h.ω t (h.A.disjoint_average_norm_dist_bounds P (h.e κ S))) := by
    unfold DenseRationalPlaceSystem.local_matrix_error block_matrix_image
    rw [h.embedding_map_base_change]
  rw [key]
  have hs' : ∀ 𝔓 ∈ s.image (fun p : PadicComplexValuation L => p.1.pol_102), 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    intro 𝔓 h_prime_20
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h_prime_20
    exact ⟨padic_complex_valuation_ideal_is_prime p, prime_cast_mem_place_ideal P p (hs p hp)⟩
  calc ∑ p ∈ s, (h.valuation_prime_model p).local_component_lifting t S
      = ∑ 𝔓 ∈ s.image (fun p : PadicComplexValuation L => p.1.pol_102), ∑ p ∈ s with p.1.pol_102 = 𝔓, (h.valuation_prime_model p).local_component_lifting t S :=
        (Finset.sum_fiberwise_of_maps_to (g := fun p : PadicComplexValuation L => p.1.pol_102)
          (by intro p hp; exact Finset.mem_image_of_mem _ hp) _).symm
    _ ≤ ∑ 𝔓 ∈ s.image (fun p : PadicComplexValuation L => p.1.pol_102),
          (h.A.pl P).T.rel (h.A.disjoint_average_norm_dist_bounds P (h.e κ' (S.map (toF t))) ⊓ h.prime_ideal_submodule_family P hP 𝔓 κ')
            (block_matrix_image (h.A.pl P).T h.ω t (h.A.disjoint_average_norm_dist_bounds P (h.e κ S)) ⊓ h.prime_ideal_submodule_family P hP 𝔓 κ') := by
        refine Finset.sum_le_sum fun 𝔓 h_prime_20 => ?_
        haveI := (hs' 𝔓 h_prime_20).1
        have eq_zero_of_rat_mul_integral : 0 < prime_ideal_index L P 𝔓 := (prime_ideal_residue_card 𝔓 (hs' 𝔓 h_prime_20).2).1
        have hF : ∀ p ∈ s.filter (fun p : PadicComplexValuation L => p.1.pol_102 = 𝔓),
            (prime_ideal_index L P 𝔓 : ℝ≥0∞) * (h.valuation_prime_model p).local_component_lifting t S =
              (h.A.pl P).T.rel (h.A.disjoint_average_norm_dist_bounds P (h.e κ' (S.map (toF t))) ⊓ h.prime_ideal_submodule_family P hP 𝔓 κ')
                (block_matrix_image (h.A.pl P).T h.ω t (h.A.disjoint_average_norm_dist_bounds P (h.e κ S)) ⊓ h.prime_ideal_submodule_family P hP 𝔓 κ') := by
          intro p hp
          rw [Finset.mem_filter] at hp
          exact h.prime_ideal_index_mul_local_bound P hP 𝔓 p (hs p hp.1) hp.2 t S
        have hcard := card_places_le_prime_ideal_index P s hs 𝔓
        have h0 : (prime_ideal_index L P 𝔓 : ℝ≥0∞) ≠ 0 := by exact_mod_cast eq_zero_of_rat_mul_integral.ne'
        have htop : (prime_ideal_index L P 𝔓 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hmul : (prime_ideal_index L P 𝔓 : ℝ≥0∞) * ∑ p ∈ s with p.1.pol_102 = 𝔓, (h.valuation_prime_model p).local_component_lifting t S ≤
            (prime_ideal_index L P 𝔓 : ℝ≥0∞) * (h.A.pl P).T.rel (h.A.disjoint_average_norm_dist_bounds P (h.e κ' (S.map (toF t))) ⊓ h.prime_ideal_submodule_family P hP 𝔓 κ')
              (block_matrix_image (h.A.pl P).T h.ω t (h.A.disjoint_average_norm_dist_bounds P (h.e κ S)) ⊓ h.prime_ideal_submodule_family P hP 𝔓 κ') := by
          rw [Finset.mul_sum, Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul]
          gcongr
        calc ∑ p ∈ s with p.1.pol_102 = 𝔓, (h.valuation_prime_model p).local_component_lifting t S
            = (prime_ideal_index L P 𝔓 : ℝ≥0∞)⁻¹ * ((prime_ideal_index L P 𝔓 : ℝ≥0∞) * ∑ p ∈ s with p.1.pol_102 = 𝔓, (h.valuation_prime_model p).local_component_lifting t S) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
          _ ≤ (prime_ideal_index L P 𝔓 : ℝ≥0∞)⁻¹ * ((prime_ideal_index L P 𝔓 : ℝ≥0∞) * (h.A.pl P).T.rel (h.A.disjoint_average_norm_dist_bounds P (h.e κ' (S.map (toF t))) ⊓ h.prime_ideal_submodule_family P hP 𝔓 κ')
                (block_matrix_image (h.A.pl P).T h.ω t (h.A.disjoint_average_norm_dist_bounds P (h.e κ S)) ⊓ h.prime_ideal_submodule_family P hP 𝔓 κ')) := by gcongr
          _ = (h.A.pl P).T.rel (h.A.disjoint_average_norm_dist_bounds P (h.e κ' (S.map (toF t))) ⊓ h.prime_ideal_submodule_family P hP 𝔓 κ')
                (block_matrix_image (h.A.pl P).T h.ω t (h.A.disjoint_average_norm_dist_bounds P (h.e κ S)) ⊓ h.prime_ideal_submodule_family P hP 𝔓 κ') := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
    _ ≤ _ :=
        prime_span_valuation_bound _ _ hT (fun N a ha => mem_span_pow_of_mem_prime_powers hP N a ha) _ hs' (h.prime_approximation_sequence P hP)
          (fun 𝔓 h_prime_20 => (h.prime_ideal_approximation_spec P hP 𝔓 (hs' 𝔓 h_prime_20)).1)
          (fun 𝔓 h_prime_20 => (h.prime_ideal_approximation_spec P hP 𝔓 (hs' 𝔓 h_prime_20)).2.1)
          (fun 𝔓 h_prime_20 => (h.prime_ideal_approximation_spec P hP 𝔓 (hs' 𝔓 h_prime_20)).2.2.1) (h.prime_ideal_submodule_family P hP)
          (fun 𝔓 h_prime_20 => (h.prime_ideal_approximation_spec P hP 𝔓 (hs' 𝔓 h_prime_20)).2.2.2) _ _ hX.1 hXs hX.2.1 hY h_mem_1290 h_loc_9511

end Ext

end com_125.Field

