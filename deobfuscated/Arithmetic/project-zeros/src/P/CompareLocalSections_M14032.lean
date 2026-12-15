module
public import P.SumEqZeroOfMomentsEqZero_M24467

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {κ m k N MonotoneOrbitBounds : ℕ}

def compare_local_sections (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N : ℕ) (h_arg_8394 : Finset (NormalizedWeightCoordinates κ k → ℤ)) (MonotoneOrbitBounds : ℕ) (x : EquivariantDomainMap 𝓔 N)
    (γ : EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds) : NormalizedWeightCoordinates κ m → ℤ :=
  fun α => (((x.2 α).val : ℤ) + lift_weight_function k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) α) / (N : ℤ)

private theorem val_add_int_of_bounds [NeZero N] (r : ZMod N) (E : ℤ) :
    (((r + (E : ZMod N)).val : ℕ) : ℤ) = ((r.val : ℤ) + E) % (N : ℤ) := by
  have h : r + (E : ZMod N) = (((r.val : ℤ) + E : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_intCast]

private theorem card_carry_pairs_le [NeZero N] (E : ℤ) :
    (((Finset.univ.filter fun r : ZMod N => ((r.val : ℤ) + E) / (N : ℤ) ≠ 0).card : ℕ) : ℤ) ≤ |E| := by
  classical
  set S := Finset.univ.filter fun r : ZMod N => ((r.val : ℤ) + E) / (N : ℤ) ≠ 0 with hS
  have hsub : S.image (fun r : ZMod N => (r.val : ℤ)) ⊆
      Finset.Ico ((N : ℤ) - E) (N : ℤ) ∪ Finset.Ico 0 (-E) := by
    intro z hz
    simp only [hS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    have wed_100 : ((r.val : ℕ) : ℤ) < N := by exact_mod_cast r.val_lt
    have height_cons_one_le_sum : (0 : ℤ) ≤ ((r.val : ℕ) : ℤ) := Int.natCast_nonneg _
    simp only [Finset.mem_union, Finset.mem_Ico]
    by_contra hc
    apply hr
    apply Int.ediv_eq_zero_of_lt <;> omega
  have hinj : Function.Injective (fun r : ZMod N => (r.val : ℤ)) := by
    intro a b h
    have h' : ((a.val : ℕ) : ℤ) = b.val := h
    exact ZMod.val_injective N (by exact_mod_cast h')
  have h1 : S.card ≤ E.toNat + (-E).toNat := by
    rw [← Finset.card_image_of_injective S hinj]
    calc _ ≤ (Finset.Ico ((N : ℤ) - E) (N : ℤ) ∪ Finset.Ico 0 (-E)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Ico ((N : ℤ) - E) (N : ℤ)).card + (Finset.Ico 0 (-E)).card := Finset.card_union_le _ _
      _ = E.toNat + (-E).toNat := by rw [Int.card_Ico, Int.card_Ico]; congr 2 <;> ring
  rw [Int.toNat_add_toNat_neg_eq_natAbs] at h1
  calc ((S.card : ℕ) : ℤ) ≤ ((E.natAbs : ℕ) : ℤ) := by exact_mod_cast h1
    _ = |E| := Int.natCast_natAbs E

private theorem sum_equivariant_eval_mul [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (α : NormalizedWeightCoordinates κ m) (g : ZMod N → ℕ) :
    (∑ x : EquivariantDomainMap 𝓔 N, g (x.2 α)) * N = Fintype.card (EquivariantDomainMap 𝓔 N) * ∑ r, g r := by
  classical
  have hsplit : ∀ h : ZMod N → ℕ, ∑ f : NormalizedWeightCoordinates κ m → ZMod N, h (f α) =
      Fintype.card ({j // j ≠ α} → ZMod N) * ∑ r, h r := by
    intro h
    rw [← (Equiv.piSplitAt α (fun _ => ZMod N)).symm.sum_comp]
    simp only [Equiv.piSplitAt_symm_apply]
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, Finset.card_univ, Finset.mul_sum]
  have hcard : Fintype.card (NormalizedWeightCoordinates κ m → ZMod N) = N * Fintype.card ({j // j ≠ α} → ZMod N) := by
    rw [Fintype.card_congr (Equiv.piSplitAt α (fun _ => ZMod N)), Fintype.card_prod, ZMod.card]
  rw [Fintype.sum_prod_type]
  simp only [hsplit, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, hcard,
    Fintype.card_coe]
  ring

theorem domain_weight_add_lift [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (h_arg_8394 : Finset (NormalizedWeightCoordinates κ k → ℤ)) (x : EquivariantDomainMap 𝓔 N)
    (γ : EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds) :
    domain_weight_vector 𝓔 N (transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds x γ) =
      domain_weight_vector 𝓔 N x + lift_weight_function k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) - (N : ℤ) • compare_local_sections 𝓔 N h_arg_8394 MonotoneOrbitBounds x γ := by
  funext α
  have h := val_add_int_of_bounds (x.2 α) (lift_weight_function k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) α)
  simp only [domain_weight_vector, transform_equivariant_map, compare_local_sections, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, Int.emod_def]
  ring

theorem compare_sections_of_orbit_bounds [NeZero N] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {h_arg_8394 : Finset (NormalizedWeightCoordinates κ k → ℤ)} {B : ℝ}
    (hB : ∀ γ α, |(domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ α : ℝ)| ≤ B) (hBN : B < N) (x : EquivariantDomainMap 𝓔 N) (γ : EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds) :
    compare_local_sections 𝓔 N h_arg_8394 MonotoneOrbitBounds x γ ∈ Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ) := by
  rw [Fintype.mem_piFinset]
  intro α
  have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have hE : |lift_weight_function k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) α| < (N : ℤ) := by
    unfold lift_weight_function
    split_ifs with h
    · have h2 : |(domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩) : ℝ)| < N :=
        lt_of_le_of_lt (hB γ _) hBN
      exact_mod_cast h2
    · simpa using hN
  have wed_100 : (((x.2 α).val : ℕ) : ℤ) < N := by exact_mod_cast (x.2 α).val_lt
  have height_cons_one_le_sum : (0 : ℤ) ≤ (((x.2 α).val : ℕ) : ℤ) := Int.natCast_nonneg _
  rw [abs_lt] at hE
  show (((x.2 α).val : ℤ) + lift_weight_function k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) α) / (N : ℤ) ∈ ({-1, 0, 1} : Finset ℤ)
  generalize ((x.2 α).val : ℤ) = v at *
  generalize lift_weight_function k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) α = E at *
  have orbit_height := Int.mul_ediv_add_emod (v + E) N
  have hr0 := Int.emod_nonneg (v + E) hN.ne'
  have hr1 := Int.emod_lt_of_pos (v + E) hN
  generalize (v + E) / (N : ℤ) = q at *
  generalize (v + E) % (N : ℤ) = s at *
  have tangent_size_one_of_height_axioms : q ≤ 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have rat_norm_inv_two_le_one : -1 ≤ q := by
    by_contra hc
    push Not at hc
    nlinarith
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem card_filter_weight_bound [NeZero N] [NeZero MonotoneOrbitBounds] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {h_arg_8394 : Finset (NormalizedWeightCoordinates κ k → ℤ)} {B : ℝ}
    (hB : ∀ γ α, |(domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ α : ℝ)| ≤ B) (hB₀ : 0 ≤ B) (hBN : B ≤ N) :
    ((Finset.univ.filter fun p : EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds => compare_local_sections 𝓔 N h_arg_8394 MonotoneOrbitBounds p.1 p.2 ≠ 0).card : ℝ) ≤
      (κ * (m + 1) * B / N) * (Fintype.card (EquivariantDomainMap 𝓔 N) * Fintype.card (EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds)) := by
  classical
  set R := Fintype.card (EquivariantDomainMap 𝓔 N) with hR
  set FinitelyGeneratedRelAlgClosedBase := Fintype.card (EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds) with h_loc_23653
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hγ : ∀ (α : NormalizedWeightCoordinates κ m) (γ : EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds),
      (((∑ x : EquivariantDomainMap 𝓔 N, if compare_local_sections 𝓔 N h_arg_8394 MonotoneOrbitBounds x γ α ≠ 0 then 1 else 0 : ℕ)) : ℝ) ≤ B / N * R := by
    intro α γ
    have hs := sum_equivariant_eval_mul (N := N) 𝓔 α
      (fun r : ZMod N => if ((r.val : ℤ) + lift_weight_function k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) α) / (N : ℤ) ≠ 0 then 1 else 0)
    have hb := card_carry_pairs_le (N := N) (lift_weight_function k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) α)
    set c := (Finset.univ.filter fun r : ZMod N =>
      ((r.val : ℤ) + lift_weight_function k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) α) / (N : ℤ) ≠ 0).card with hc
    have hE : |(lift_weight_function k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) α : ℝ)| ≤ B := by
      unfold lift_weight_function
      split_ifs with h
      · exact hB γ _
      · simpa using hB₀
    have hb' : (c : ℝ) ≤ B := by
      have : ((c : ℤ) : ℝ) ≤ ((|lift_weight_function k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) α| : ℤ) : ℝ) := by exact_mod_cast hb
      push_cast at this
      linarith
    have det_eq_weight_two_minor : (∑ x : EquivariantDomainMap 𝓔 N, if compare_local_sections 𝓔 N h_arg_8394 MonotoneOrbitBounds x γ α ≠ 0 then 1 else 0 : ℕ) * N = R * c := by
      rw [hc, Finset.card_filter]
      exact hs
    have hs' : (((∑ x : EquivariantDomainMap 𝓔 N, if compare_local_sections 𝓔 N h_arg_8394 MonotoneOrbitBounds x γ α ≠ 0 then 1 else 0 : ℕ)) : ℝ) * N =
        R * c := by exact_mod_cast det_eq_weight_two_minor
    rw [div_mul_eq_mul_div, le_div_iff₀ hN, hs']
    nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have hα : ∀ α : NormalizedWeightCoordinates κ m, ((Finset.univ.filter fun p : EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds =>
      compare_local_sections 𝓔 N h_arg_8394 MonotoneOrbitBounds p.1 p.2 α ≠ 0).card : ℝ) ≤ B / N * (R * FinitelyGeneratedRelAlgClosedBase) := by
    intro α
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm, Nat.cast_sum]
    calc _ ≤ ∑ γ : EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds, B / N * R := Finset.sum_le_sum fun γ _ => hγ α γ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsub : (Finset.univ.filter fun p : EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds => compare_local_sections 𝓔 N h_arg_8394 MonotoneOrbitBounds p.1 p.2 ≠ 0) ⊆
      Finset.univ.biUnion fun α : NormalizedWeightCoordinates κ m =>
        Finset.univ.filter fun p : EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds => compare_local_sections 𝓔 N h_arg_8394 MonotoneOrbitBounds p.1 p.2 α ≠ 0 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
    by_contra hc
    push Not at hc
    exact hp (funext hc)
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc _ ≤ ((∑ α : NormalizedWeightCoordinates κ m, (Finset.univ.filter fun p : EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds =>
        compare_local_sections 𝓔 N h_arg_8394 MonotoneOrbitBounds p.1 p.2 α ≠ 0).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ α : NormalizedWeightCoordinates κ m, B / N * (R * FinitelyGeneratedRelAlgClosedBase) := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun α _ => hα α
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      push_cast
      ring

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_4
