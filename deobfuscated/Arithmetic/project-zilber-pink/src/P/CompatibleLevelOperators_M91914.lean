import P.EventuallyNormSubFderivLeSecondVariabl_M13857

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.polynomial_ideal_degree_condition
open SiegelGeometry.scalar_extension_condition_1 finite_scale_index.N
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {n : ℕ}

def Mat_100 (j : K →+* L) (𝒪 : Set (ValuationSubring L)) (z : L) (c : ℕ) (ψ : K) : Prop :=
  ∀ O ∈ 𝒪, O.valuation (j ψ) = O.valuation z ^ c
structure BoundedCoefficientFamily (j : K →+* L) (𝒪 : Set (ValuationSubring L)) (z : L) (A N : ℕ) (a : K → ℕ) (t : Fin n → K) (Ψ : Finset K) : Prop where
  map_zeta_ratio_inv_action : ∀ O ∈ 𝒪, O.valuation z ≤ 1
  exists_symplectic_action_with_shift : ∀ O ∈ 𝒪, (N : L)⁻¹ ∈ O
  t1 : ∀ O ∈ 𝒪, ∀ i, O.valuation (j (t i)) ≤ O.valuation z ^ a (t i)
  le : ∀ ψ ∈ Ψ, a ψ ≤ A
  u1 : ∀ ψ ∈ Ψ, (∀ O ∈ 𝒪, O.valuation (j ψ) ≤ O.valuation z ^ a ψ) → Mat_100 j 𝒪 z (a ψ) ψ
  mem_subfield_of_algebraic_sequence : ∀ ψ ∈ Ψ, ∀ c, Mat_100 j 𝒪 z c ψ → Mat_100 j 𝒪 z (a ψ) ψ
  triple_sub_one_mul_eq_zero : ∀ ψ ∈ Ψ, ∀ ψ' ∈ Ψ, ψ - ψ' ∈ Ψ → a ψ ≤ a ψ' → a ψ ≤ a (ψ - ψ')
  u4 : ∀ ψ ∈ Ψ, (∀ O ∈ 𝒪, O.valuation z = 1 → ∀ g ∈ CompatibleRingLift O, (∀ i, g (j (t i)) = j (t i)) → g (j ψ) = j ψ) →
    (∀ O ∈ 𝒪, O.valuation z ^ A ≤ O.valuation (j ψ)) → Mat_100 j 𝒪 z (a ψ) ψ
def WeightFiltrationSplitting (x t : Fin n → K) (Ψ h_loc_7724 B : Finset K) : Prop := ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L),
  (∀ i, ι (j (t i)) = j (t i)) → ((∀ ψ ∈ Ψ, ι (j ψ) = j ψ) ∧ ∀ i, ι (j (x i)) = j (x i)) ∨
    ∃ ψ ∈ Ψ, ∃ ψ' ∈ h_loc_7724, ∃ b ∈ B, (ι (j ψ) - j ψ) * j b = j ψ'
structure CompatibleLevelOperators (x : Fin n → K) (Ψ B : Finset K) (N : ℕ) (a : K → ℕ) (t : Fin n → K) : Prop where
  mem : ∀ i, t i ∈ Ψ
  int : ∀ O : ValuationSubring K, (∀ i, t i ∈ O) → (N : K)⁻¹ ∈ O → ∀ i, x i ∈ O
  weighted_monomial_mem : WeightFiltrationSplitting x t Ψ Ψ B
  ord : ∀ (L : Type) [Field L] [CharZero L] (j : K →+* L) 𝒪 z A, BoundedCoefficientFamily j 𝒪 z A N a t Ψ → ∀ ψ ∈ Ψ, Mat_100 j 𝒪 z (a ψ) ψ
def MonomialPhaseOperator (x : Fin n → K) (Φ : Finset K) : Prop := ∃ (Ψ B : Finset K) (N : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ ψ ∈ mem_valuation_subring_of_over x) ∧
  (∀ b ∈ B, b ∈ mem_valuation_subring_of_over x) ∧ ∀ a, ∃ t, CompatibleLevelOperators x Ψ B N a t

variable {j : K →+* L} {𝒪 : Set (ValuationSubring L)} {z : L} {A N : ℕ} {a : K → ℕ} {t x : Fin n → K} {Ψ Φ B : Finset K}

omit [CharZero K] in
theorem BoundedCoefficientFamily.mono (c : BoundedCoefficientFamily j 𝒪 z A N a t Ψ) {m N' : ℕ} {t' : Fin m → K} (is_compatible_lie_extension : 0 < N) (d : N' ∣ N) (h : ∀ i, ∃ k, t' i = t k)
    (s : Φ ⊆ Ψ) : BoundedCoefficientFamily j 𝒪 z A N' a t' Φ :=
  ⟨c.map_zeta_ratio_inv_action, fun O o => inv_nat_cast_mem_of_dvd (c.exists_symplectic_action_with_shift O o) is_compatible_lie_extension d, fun O o i => (h i).elim fun k e => e ▸ c.t1 O o k, fun ψ m => c.le ψ (s m),
    fun ψ m => c.u1 ψ (s m), fun ψ m => c.mem_subfield_of_algebraic_sequence ψ (s m), fun ψ m ψ' m' k => c.triple_sub_one_mul_eq_zero ψ (s m) ψ' (s m') (s k),
    fun ψ m u => c.u4 ψ (s m) fun O o e g i f => u O o e g i fun k => (h k).elim fun l e => e ▸ f l⟩

variable [IsAlgClosed K]

omit [CharZero K] in
theorem reduce_to_relatively_closed_field (H : ∀ F, F ≠ 0 → MonomialPhaseOperator x {eval_int_mv_polynomial x F}) (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ mem_valuation_subring_of_over x) : MonomialPhaseOperator x Φ := by
  classical
  choose! s s1 s2 using fun φ (h : φ ∈ Φ) => conj (hΦ φ h).2
  obtain ⟨F, fixed_subfield, hF⟩ := eval_div_mem_valuation_subring (x := x) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ)) fun d h => by
    obtain h | h := Finset.mem_union.1 h
    · exact (hΦ d h).2
    obtain ⟨φ, m, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, h', rfl⟩ := Finset.mem_image.1 h
    exact sub_mem (s1 φ m r h') (hΦ φ m).2
  obtain ⟨Ψ, B, N, sub, is_compatible_lie_extension, hΨ, hB, H⟩ := H F fixed_subfield
  have mF := sub (Finset.mem_singleton_self _)
  have h1 : ∀ ψ ∈ Ψ ∪ Φ, ψ ≠ 0 ∧ ψ ∈ mem_valuation_subring_of_over x := fun ψ h => (Finset.mem_union.1 h).elim (hΨ ψ) (hΦ ψ)
  have h2 : ∀ b ∈ B ∪ Finset.image (eval_int_mv_polynomial x F / ·) _, b ∈ mem_valuation_subring_of_over x := fun b h =>
    (Finset.mem_union.1 h).elim (hB b) fun h => Finset.forall_mem_image.2 (fun d => hF d) b h
  refine ⟨_, _, N, Finset.subset_union_right, is_compatible_lie_extension, h1, h2, fun a => (H a).imp fun t exists_ring_maps_with_nilpotent_images => ?_⟩
  have sp : WeightFiltrationSplitting x t (Ψ ∪ Φ) Ψ (B ∪ Finset.image (eval_int_mv_polynomial x F / ·) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ))) := fun L _ j ι h => by
    obtain ⟨f1, f2⟩ | ⟨ψ, m, ψ', m', b, combine_algebra_blocks, e⟩ := exists_ring_maps_with_nilpotent_images.weighted_monomial_mem L j ι h
    · by_cases f : ∀ φ ∈ Φ, ι (j φ) = j φ
      · exact .inl ⟨fun ψ h => (Finset.mem_union.1 h).elim (f1 ψ) (f ψ), f2⟩
      obtain ⟨φ, m, ne⟩ : ∃ φ ∈ Φ, ι (j φ) ≠ j φ := by simpa using f
      obtain ⟨r, hr, e⟩ := s2 φ m L j ι f2
      refine .inr ⟨φ, Finset.mem_union_right _ m, _, mF, _, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨φ, m, Finset.mem_image_of_mem _ hr⟩))), ?_⟩
      rw [map_div₀, map_sub, e, mul_div_cancel₀ _ (sub_ne_zero.2 ne)]
    · exact .inr ⟨ψ, Finset.mem_union_left _ m, ψ', m', b, Finset.mem_union_left _ combine_algebra_blocks, e⟩
  refine ⟨fun i => Finset.mem_union_left _ (exists_ring_maps_with_nilpotent_images.mem i), exists_ring_maps_with_nilpotent_images.int, fun L _ j ι h => (sp L j ι h).imp_right
    fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, m, ψ', Finset.mem_union_left _ m', h⟩, fun L _ _ j 𝒪 z A c φ m => ?_⟩
  have M := exists_ring_maps_with_nilpotent_images.ord L j 𝒪 z A (c.mono is_compatible_lie_extension dvd_rfl (fun i => ⟨i, rfl⟩) Finset.subset_union_left)
  have az : ∀ O ∈ 𝒪, ∀ b ∈ mem_valuation_subring_of_over x, j b ∈ O := fun O o b hb => mem_valuation_intersection_iff.1 hb (O.comap j) (exists_ring_maps_with_nilpotent_images.int _ (fun k =>
    O.mem_of_valuation_le_one _ ((c.t1 O o k).trans (pow_le_one' (c.map_zeta_ratio_inv_action O o) _)))
      (show j _ ∈ O by rw [map_inv₀, map_natCast]; exact c.exists_symplectic_action_with_shift O o))
  refine (Finset.mem_union.1 m).elim (M φ) fun m' => c.u4 φ m (fun O o map_zeta_ratio_inv_action g compatible_lift_of_unit_eval fx => (sp L j g fx).elim (·.1 φ m)
    fun ⟨ψ, h, ψ', h', b, hb, e⟩ => absurd ?_ (mul_lt_one_of_le_of_lt_3 (valuation_aeval_le_pow (az O o b (h2 b hb))) (compatible_lift_of_unit_eval _ (az O o ψ (h1 ψ h).2))).ne) fun O o => ?_
  · rw [← map_mul, mul_comm, e, M ψ' h' O o, map_zeta_ratio_inv_action, one_pow]
  · refine (pow_le_pow_of_le_one zero_le (c.map_zeta_ratio_inv_action O o) (c.le _ (Finset.mem_union_left _ mF))).trans ((M _ mF O o).ge.trans ?_)
    rw [← mul_div_cancel₀ (eval_int_mv_polynomial x F) (hΦ φ m').1, map_mul, map_mul]
    exact mul_le_of_le_one_right' (valuation_aeval_le_pow (az O o _ (hF φ (Finset.mem_union_left _ m'))))

omit [IsAlgClosed K] in
theorem valuation_comparison_of_relations (x : Fin 0 → K) (F : MvPolynomial (Fin 0) ℤ) (fixed_subfield : F ≠ 0) : MonomialPhaseOperator x {eval_int_mv_polynomial x F} := by
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) F
  have c0 : c ≠ 0 := MvPolynomial.C_ne_zero.1 fixed_subfield
  rw [eq_intCast, map_intCast]
  refine ⟨_, ∅, _, subset_rfl, Int.natAbs_pos.2 c0, fun ψ h => Finset.mem_singleton.1 h ▸ ⟨Int.cast_ne_zero.2 c0,
    intCast_mem _ c⟩, by simp, fun a => ⟨x, (·.elim0), fun _ h _ => h, fun L _ j ι h => .inl ⟨by simp, h⟩,
      fun L _ _ j 𝒪 z A k ψ h => k.mem_subfield_of_algebraic_sequence ψ h 0 fun O o => ?_⟩⟩
  rw [Finset.mem_singleton.1 h, map_intCast, pow_zero]
  exact exists_monic_of_mem_valuation_subrings (k.exists_symplectic_action_with_shift O o) (Int.natAbs_pos.2 c0) (Int.dvd_natAbs.2 dvd_rfl)

omit [CharZero K] [IsAlgClosed K] [CharZero L] in
theorem rational_adjoint_span_prod (S : Multiset K) (h : ∀ q ∈ S, Mat_100 j 𝒪 z (a q) q) : Mat_100 j 𝒪 z (S.map a).sum S.prod := fun O o => by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons q S ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, map_mul, map_mul, pow_add,
      h q (Multiset.mem_cons_self _ _) O o, ih fun q m => h q (Multiset.mem_cons_of_mem m)]
omit [CharZero K] [IsAlgClosed K] [Field K] in
theorem ex_cons (p : K) (t : Fin n → K) : ∃ T : Fin (n + 1) → K, T ∘ Fin.succ = t ∧
    ∀ q : K → Prop, (∀ i, q (T i)) ↔ q p ∧ ∀ i, q (t i) := ⟨Fin.cons p t, rfl, fun _ => Fin.forall_fin_succ⟩
omit [CharZero K] [IsAlgClosed K] in
theorem witt_coordinate_lift_of_subset_adjoin {S : Subring K} {p q : K} (h : p - q ∈ S) : p ∈ S ↔ q ∈ S :=
  ⟨fun m => sub_sub_cancel p q ▸ sub_mem m h, fun m => sub_add_cancel p q ▸ add_mem h m⟩

theorem weighted_and_affine_bounds (sh : binary_polynomial_valuation_compatibility) (ih : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x → (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ mem_valuation_subring_of_over x) → MonomialPhaseOperator x Φ)
    {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) (F : MvPolynomial (Fin (n + 1)) ℤ) (fixed_subfield : F ≠ 0) : MonomialPhaseOperator x {eval_int_mv_polynomial x F} := by
  classical
  obtain ⟨x', P, y, N, S, μ, ν, k, is_compatible_lie_extension, a1, a2, a3, hP, hA, hS, d1, d2, e⟩ := valuation_estimate_of_local_coordinates sh hx fixed_subfield
  have az : ∀ b ∈ mem_valuation_subring_of_over x', b ∈ mem_valuation_subring_of_over x := fun b h => mem_valuation_intersection_iff.2 fun O o => mem_valuation_intersection_iff.1 h O fun i => mem_valuation_intersection_iff.1 (a1 i) O o
  have ist_101 : AlgebraicIndependent ℚ x' := by
    obtain ⟨T, rfl, h⟩ := ex_cons y x'
    obtain ⟨b, c⟩ := (h (· ∈ divisor_section_space_1 T)).1 (coordinate_mem_generated T)
    exact (algebraic_independent_of_section_generators hx (hA (divisor_section_space_1 T) c b (by simpa using rat_cast_mem T (N : ℚ)⁻¹))).comp _ (Fin.succ_injective n)
  obtain ⟨Ψ, B, N', sub, h_loc_457, hΨ, hB, H⟩ := ih x' ((Finset.image₂ (· - ·) P P).erase 0) ist_101
    fun d h => ⟨Finset.ne_of_mem_erase h, by
      obtain ⟨p, m, q, m', e⟩ := Finset.mem_image₂.1 (Finset.mem_of_mem_erase h)
      rw [← e, ← sub_sub_sub_cancel_right p q y]
      exact sub_mem (hP p m).2 (hP q m').2⟩
  have transfer_definable_iff_from_distinguished_model : ∀ p ∈ P, ∀ q ∈ P, p = q ∨ p - q ∈ Ψ := fun p m q m' => (eq_or_ne p q).imp_right fun ne =>
    sub (Finset.mem_erase.2 ⟨sub_ne_zero.2 ne, Finset.mem_image₂_of_mem m m'⟩)
  obtain ⟨Ω, cs⟩ : ∃ Ω : Finset K, ∀ p : K → Prop, (∀ ψ ∈ Ω, p ψ) ↔ p (eval_int_mv_polynomial x F) ∧ (∀ ψ ∈ P, p ψ) ∧ ∀ ψ ∈ Ψ, p ψ :=
    ⟨insert (eval_int_mv_polynomial x F) (P ∪ Ψ), fun p => by rw [Finset.forall_mem_insert, Finset.forall_mem_union]⟩
  obtain ⟨s0, s1, s2⟩ := (cs (· ∈ Ω)).1 fun _ => id
  have coordinate_linear_map_2 := mul_pos is_compatible_lie_extension h_loc_457
  refine ⟨Ω, B, _, Finset.singleton_subset_iff.2 s0, coordinate_linear_map_2, (cs _).2 ⟨⟨(fraction_field_image_of_independent hx).eval_ne_zero_iff_eventually fixed_subfield, aeval_mem_of_integral_coeffs _ (generator_mem_1 x) F⟩,
    fun p m => (hP p m).imp_right fun h => (witt_coordinate_lift_of_subset_adjoin (az _ h)).2 a2, fun ψ m => (hΨ ψ m).imp_right (az ψ)⟩,
    fun b h => az b (hB b h), fun a => ?_⟩
  obtain ⟨t, exists_ring_maps_with_nilpotent_images⟩ := H a
  obtain ⟨p, mp, homogeneous_relation_matrix⟩ := P.exists_max_image a ⟨y, a3⟩
  obtain ⟨T, T1, hT⟩ := ex_cons p t
  refine ⟨T, (hT (· ∈ Ω)).2 ⟨s1 p mp, fun i => s2 _ (exists_ring_maps_with_nilpotent_images.mem i)⟩, fun O o h => ?_, fun L _ j ι h => ?_, fun L _ _ j 𝒪 z A c => ?_⟩
  · obtain ⟨o, o'⟩ := (hT (· ∈ O)).1 o
    have := exists_ring_maps_with_nilpotent_images.int O o' (inv_nat_cast_mem_of_dvd h coordinate_linear_map_2 (dvd_mul_left _ _))
    exact hA O.toSubring this ((witt_coordinate_lift_of_subset_adjoin (S := O.toSubring) (mem_valuation_intersection_iff.1 (hP p mp).2 O this)).1 o)
      (inv_nat_cast_mem_of_dvd (A := O) h coordinate_linear_map_2 (dvd_mul_right _ _))
  · obtain ⟨h, h'⟩ := (hT fun b => ι (j b) = j b).1 h
    refine (exists_ring_maps_with_nilpotent_images.weighted_monomial_mem L j ι h').imp (fun ⟨f1, f2⟩ => ?_) fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, s2 _ m, ψ', s2 _ m', h⟩
    have map_ring_bifiltration_exp_mul_exp : ∀ q ∈ P, ι (j q) = j q := fun q m => (transfer_definable_iff_from_distinguished_model q m p mp).elim (fun e => by rw [e, h]) fun d =>
      (witt_coordinate_lift_of_subset_adjoin (S := ((ι : L →+* L).comp j).eqLocus j) (f1 _ d)).2 h
    have lie_bracket_matrix_intertwine := hA (((ι : L →+* L).comp j).eqLocus j) f2 (map_ring_bifiltration_exp_mul_exp y a3) (show ι (j _) = j _ by simp)
    exact ⟨(cs fun ψ => ι (j ψ) = j ψ).2 ⟨aeval_mem_of_integral_coeffs _ lie_bracket_matrix_intertwine F, map_ring_bifiltration_exp_mul_exp, f1⟩, lie_bracket_matrix_intertwine⟩
  have M := exists_ring_maps_with_nilpotent_images.ord L j 𝒪 z A (c.mono coordinate_linear_map_2 (dvd_mul_left _ _) (fun i => ⟨i.succ, (congrFun T1 i).symm⟩) s2)
  have h_mem_1687 : ∀ q ∈ P, Mat_100 j 𝒪 z (a q) q := fun q m => c.u1 q (s1 q m) fun O o => by
    have l := ((hT fun b => O.valuation (j b) ≤ O.valuation z ^ a b).1 (c.t1 O o)).1.trans
      (pow_le_pow_of_le_one zero_le (c.map_zeta_ratio_inv_action O o) (homogeneous_relation_matrix q m))
    obtain e | d := transfer_definable_iff_from_distinguished_model q m p mp
    · rwa [← e] at l
    have := O.valuation.map_add_le ((M _ d O o).trans_le (pow_le_pow_of_le_one zero_le (c.map_zeta_ratio_inv_action O o)
      (c.triple_sub_one_mul_eq_zero q (s1 q m) p (s1 p mp) (s2 _ d) (homogeneous_relation_matrix q m)))) l
    rwa [← map_add, sub_add_cancel] at this
  refine (cs fun ψ => Mat_100 j 𝒪 z (a ψ) ψ).2 ⟨c.mem_subfield_of_algebraic_sequence _ s0 (S.map a).sum fun O o => ?_, h_mem_1687, M⟩
  have h := inv_nat_cast_mem_of_dvd (c.exists_symplectic_action_with_shift O o) coordinate_linear_map_2 (dvd_mul_right _ _)
  have := congrArg (fun b => O.valuation (j b)) e
  simp only [map_mul, map_pow, map_intCast, exists_monic_of_mem_valuation_subrings h is_compatible_lie_extension d1, exists_monic_of_mem_valuation_subrings h is_compatible_lie_extension d2, one_pow, one_mul] at this
  exact this.trans (rational_adjoint_span_prod S (fun q m => h_mem_1687 q (hS q m)) O o)

theorem local_congruence_of_intertwining (sh : binary_polynomial_valuation_compatibility) (n : ℕ) : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x →
    (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ mem_valuation_subring_of_over x) → MonomialPhaseOperator x Φ := by
  induction n with
  | zero => exact fun x _ _ => reduce_to_relatively_closed_field (valuation_comparison_of_relations x)
  | succ n ih => exact fun _ _ h => reduce_to_relatively_closed_field (weighted_and_affine_bounds sh ih h)

end finite_scale_index.H.polynomial_ideal_degree_condition
