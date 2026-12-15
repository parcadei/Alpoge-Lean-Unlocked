module
public import P.FiniteFamilyCondition_M17961

public section

universe u

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open GradedFreeComplex

variable {ι B : Type u} [CommRing B] {κ : Type*}

private theorem mem_sub_support_or {f g : polynomial_algebra_2 ι B} {a : ι → ℤ}
    (ha : a ∈ (f - g).coeff.support) : a ∈ f.coeff.support ∨ a ∈ g.coeff.support := by
  classical
  exact Finset.mem_union.1 (Finsupp.support_sub ha)

private theorem FixedSupportCoefficients.fg_adjoin_and_is_transcendence_basis {n : ℕ} {c d : Finset ι → κ → polynomial_algebra_2 ι B}
    (hc : FixedSupportCoefficients n c) (hd : FixedSupportCoefficients n d) : FixedSupportCoefficients n (c - d) where
  card_eq J blo_104 := by
    by_contra hn
    have hc0 : c J = 0 := by_contra fun h => hn (hc.card_eq J h)
    have has_matrix_derivative_at_ratio : d J = 0 := by_contra fun h => hn (hd.card_eq J h)
    exact blo_104 (by simp [hc0, has_matrix_derivative_at_ratio])
  supported_on_of_depends_on J l a ha :=
    (mem_sub_support_or ha).elim (hc.supported_on_of_depends_on J l a) (hd.supported_on_of_depends_on J l a)

private theorem weighted_coefficient_condition.fg_adjoin_and_is_transcendence_basis [Fintype ι] {μ : κ → ℤ}
    {c d : Finset ι → κ → polynomial_algebra_2 ι B} (hc : weighted_coefficient_condition μ c)
    (hd : weighted_coefficient_condition μ d) : weighted_coefficient_condition μ (c - d) := fun J l a ha =>
  (mem_sub_support_or ha).elim (hc J l a) (hd J l a)

private theorem alternating_face_sum_sub [LinearOrder ι] {M : Type*} [AddCommGroup M] (c d : Finset ι → M) :
    alternating_face_sum (c - d) = alternating_face_sum c - alternating_face_sum d := by
  funext J
  simp [alternating_face_sum, smul_sub, Finset.sum_sub_distrib]

theorem finite_face_sum_identity : finite_configuration_condition_6.{u} := by
  intro h_diff_20 hdiff hact hcomm hlift hloc h_loc_22401 ι B _ _ _ _ C q n m d₀ hn hex exists_square_parameter_configuration c e hc hch he
    hce
  obtain ⟨e₁, he₁, h_le_7564, h_arg_6328⟩ := hlift ι B C q (n + 1) m e he
    (hce ▸ (hdiff ι B _ n (C.polynomial_bound_of_radial_contraction q m) c).2 hch)
  have h_loc_18135 := hdiff ι B _ (n + 1) (C.polynomial_bound_of_radial_contraction (q + 1) m) e₁
  obtain ⟨u, hu, h_loc_16036, h_loc_5603⟩ : ∃ u, FixedSupportCoefficients (n + 2) u ∧
      weighted_coefficient_condition (C.polynomial_bound_of_radial_contraction (q + 2) m) u ∧ C.graded_boundary (q + 1) u = alternating_face_sum e₁ := by
    by_cases hr : n + 2 ≤ Fintype.card ι
    · refine hloc ι B C q d₀ (hex hr) (n + 2) m _ (by omega) (h_loc_18135.1 he₁) (h_loc_18135.2 h_le_7564) ?_
      rw [(hcomm ι B C q).1, h_arg_6328, ← hce, h_diff_20]
    · refine ⟨0, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
        fun J l a ha => by simp at ha, ?_⟩
      funext J
      by_contra blo_104
      have := (h_loc_18135.1 he₁).card_eq J (Ne.symm (by simpa [graded_boundary] using blo_104))
      have := J.card_le_univ
      omega
  obtain ⟨b', f', hb', h_arg_1979, -, -, h_arg_7318⟩ := exists_square_parameter_configuration e₁ u he₁ h_le_7564 hu h_loc_5603.symm
  have h_loc_19198 : alternating_face_sum (c - C.graded_boundary q b') = 0 := by
    rw [alternating_face_sum_sub, ← (hcomm ι B C q).1, hce, ← h_arg_6328, h_arg_7318, (hcomm ι B C q).2.2,
      (hcomm ι B C q).2.1, add_sub_cancel_left]
  obtain ⟨b, hb, h_loc_13085, hbc⟩ := h_loc_22401 ι B _ n (C.polynomial_bound_of_radial_contraction q m) _
    (hc.fg_adjoin_and_is_transcendence_basis ((hact ι B C q n m b').1 hb')) (hch.fg_adjoin_and_is_transcendence_basis ((hact ι B C q n m b').2 h_arg_1979)) h_loc_19198
    (fun h => by omega)
  exact ⟨b, b', hb, h_loc_13085, hb', h_arg_1979, by rw [hbc, sub_add_cancel]⟩

end w_arith.AbelianHeights_1.curve_open_pair_data
