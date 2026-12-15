module
public import P.SkolemZerosPeriodic_M75280

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

private theorem finite_bounded_int_vector_pairs (N M : ℕ) :
    {p : (Fin N → ℤ) × (Fin N → ℤ) | (∀ i, |p.1 i| ≤ M) ∧ ∀ i, |p.2 i| ≤ M}.Finite := by
  have hI : (Set.pi Set.univ fun _ : Fin N => Set.Icc (-(M : ℤ)) M).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hI.prod hI).subset ?_
  rintro ⟨c, u⟩ ⟨hc, hu⟩
  exact ⟨fun i _ => abs_le.mp (hc i), fun i _ => abs_le.mp (hu i)⟩

open Classical in
private def integer_pair_code (N : ℕ) (p : (Fin N → ℤ) × (Fin N → ℤ)) : ℕ :=
  if h : ∃ k, recSeq_1 N p.1 p.2 k = 0 then Nat.find h else 0

private def bounded_vector_pair_count (N M : ℕ) : ℕ :=
  Classical.choose ((finite_bounded_int_vector_pairs N M).image (integer_pair_code N)).bddAbove

private theorem recurrence_size_le (N M : ℕ) (c u0 : Fin N → ℤ)
    (hc : ∀ i, |c i| ≤ M) (hu : ∀ i, |u0 i| ≤ M) :
    integer_pair_code N (c, u0) ≤ bounded_vector_pair_count N M :=
  Classical.choose_spec ((finite_bounded_int_vector_pairs N M).image (integer_pair_code N)).bddAbove
    ⟨(c, u0), ⟨hc, hu⟩, rfl⟩

theorem recurrence_field_bound : skolem_zero_condition_3 := by
  refine ⟨bounded_vector_pair_count, fun N M c u0 hc hu h => ⟨integer_pair_code N (c, u0), ?_, ?_⟩⟩
  · exact recurrence_size_le N M c u0 hc hu
  · simp only [integer_pair_code, h, ↓reduceDIte]
    exact Nat.find_spec h

end w_arith.Roth_1.Subspace_1
