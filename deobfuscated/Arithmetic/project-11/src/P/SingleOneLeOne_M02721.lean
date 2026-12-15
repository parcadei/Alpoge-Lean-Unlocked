import P.BoundedAdjointLattice_M66795

noncomputable section

namespace ExplicitBounds_1.determinant_system_condition
open Ari_102 w_arith
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open scoped NNReal

variable {T : w_arith.FiniteVariableData} {s : RationalUltrascale} {m : ℕ}

private theorem one_le_scale (h : AdmissibleScaleParameters T s m) : (1 : ℝ) ≤ m :=
  Nat.one_le_cast.2 (h.height_parameters.card.2.2.trans_le h.jet_submodule_le)

private theorem abs_le_twice_cube (h : AdmissibleScaleParameters T s m) {x : ℝ} (h₁ : -(m : ℝ) ≤ x)
    (h₂ : x ≤ (m : ℝ) ^ 3 + m) : |x| ≤ 2 * (m : ℝ) ^ 3 := by
  have hm := one_le_scale h
  have := le_self_pow₀ hm (n := 3) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private theorem one_le_scale_cube (h : AdmissibleScaleParameters T s m) : 1 ≤ (m : ℝ) ^ 3 :=
  one_le_pow₀ (one_le_scale h)

private theorem exists_generator_index (h : T.AdmissibleHeightParameters) (l : T.ι) : ∃ β : G.FilteredNilpotentGenerators T.dep, G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

private theorem dependency_size_le_sq (h : T.AdmissibleHeightParameters) (U : Finset T.ι) : G.o097893 T.dep U ≤ T.k ^ 2 := by
  refine (Finset.card_le_univ _).trans ?_
  calc Fintype.card (G.FilteredNilpotentGenerators T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
        Fintype.card_le_of_injective (fun β => (β.1.1, ⟨β.1.2, β.2.trans_le (h.dep _).2⟩))
          fun a b e => by
            simp only [Prod.mk.injEq, Fin.mk.injEq] at e
            exact Subtype.ext (Prod.ext e.1 e.2)
    _ ≤ T.k ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_fin, sq]
        exact Nat.mul_le_mul h.card.1 h.card.2.1

private theorem bounded_adjoint_lattice_of_bounds (h : AdmissibleScaleParameters T s m) {a : residue_space T} (hy : a.y = 0)
    (hle : ∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) (h_loc_2946 : ∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β)
    (h_loc_13319 : |a.β| ≤ 2 * (m : ℝ) ^ 3) : residue_space.BoundedAdjointLattice T m a :=
  ⟨hle, h_loc_2946, h_loc_13319, fun _ => hy ▸ h.height_parameters.zero⟩

private theorem single_one_le_one (β β' : G.FilteredNilpotentGenerators T.dep) :
    (Pi.single β (1 : ℝ≥0) : G.FilteredNilpotentGenerators T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | eva_108 <;> simp [*]

private theorem compact_chart_frame_bounds (h : AdmissibleScaleParameters T s m) (β : G.FilteredNilpotentGenerators T.dep) {α : ℝ}
    (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    residue_space.BoundedAdjointLattice T m (G.RationalUltrascale.compact_chart_density_gluing T.dep β α) ∧ residue_space.FunctionFieldFrameBounds T (G.RationalUltrascale.compact_chart_density_gluing T.dep β α) :=
  ⟨bounded_adjoint_lattice_of_bounds h rfl (fun β' => ⟨single_one_le_one β β', single_one_le_one β β'⟩)
    ⟨β, .inl (by simp [G.RationalUltrascale.compact_chart_density_gluing])⟩ hα, rfl, le_rfl⟩

private theorem single_coordinate_frame_bounds (h : AdmissibleScaleParameters T s m) (β : G.FilteredNilpotentGenerators T.dep) :
    residue_space.BoundedAdjointLattice T m ⟨0, 0, Pi.single β 1, 0⟩ ∧
      residue_space.FunctionFieldFrameBounds T (⟨0, 0, Pi.single β 1, 0⟩ : residue_space T) :=
  ⟨bounded_adjoint_lattice_of_bounds h rfl (fun β' => ⟨zero_le_one, single_one_le_one β β'⟩)
    ⟨β, .inr (by simp)⟩ (by simp), rfl, fun _ => zero_le⟩

private theorem local_mean_square_frame_bounds (h : AdmissibleScaleParameters T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1)
    (h_loc_2946 : ∃ l, 1 / 2 ≤ ω l) (h_loc_18427 : 0 ≤ γ) (hγ : γ ≤ m) :
    residue_space.BoundedAdjointLattice T m (G.RationalUltrascale.mat_100 T.dep s ω γ) ∧
      residue_space.FunctionFieldFrameBounds T (G.RationalUltrascale.mat_100 T.dep s ω γ) := by
  obtain ⟨l, hl⟩ := h_loc_2946
  obtain ⟨β, rfl⟩ := exists_generator_index h.height_parameters l
  refine ⟨bounded_adjoint_lattice_of_bounds h rfl (fun _ => ⟨zero_le_one, hω _⟩) ⟨β, .inr hl⟩ ?_, rfl,
    fun _ => zero_le⟩
  have : γ * s.N ≤ γ := mul_le_of_le_one_right h_loc_18427 h.period_index_le_exp
  have := one_le_scale_cube h
  exact abs_le_twice_cube h (x := γ * s.N) (by nlinarith [s.period_index_pos]) (by linarith)

private theorem entrywise_approx_adjoint_lattice_bound (h : AdmissibleScaleParameters T s m) {y : residue_index_type T} {U : Finset T.ι} {θ : ℝ}
    (hU : U.Nonempty) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ m) (hy : y.2 = false → y.1 ∈ T.small) :
    residue_space.BoundedAdjointLattice T m (G.RationalUltrascale.mab_100 T.dep s y U θ) := by
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, rfl⟩ := exists_generator_index h.height_parameters l
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, .inl ?_⟩, ?_, hy⟩
  · simp only [G.RationalUltrascale.mab_100]
    split_ifs <;> simp
  · simp [G.RationalUltrascale.mab_100, hl]
  have hnb : (G.o097893 T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (dependency_size_le_sq h.height_parameters U).trans (Nat.pow_le_pow_left h.jet_submodule_le 2)
  have hA : (G.o097893 T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m :=
    mul_le_mul hnb h.generated_subring_le s.cartan_matrix_a_pos_def.le (sq_nonneg _)
  have : θ * s.N ≤ θ := mul_le_of_le_one_right hθ₀ h.period_index_le_exp
  have := mul_nonneg (Nat.cast_nonneg (G.o097893 T.dep U)) s.cartan_matrix_a_pos_def.le
  have := mul_nonneg hθ₀ s.period_index_pos.le
  exact abs_le_twice_cube h (by simp only [G.RationalUltrascale.mab_100]; linarith)
    (by simp only [G.RationalUltrascale.mab_100]; nlinarith)

private theorem exists_bounded_adjoint_frame (h : AdmissibleScaleParameters T s m) :
    (G.RationalUltrascale.M T.dep s : BoundedLatticePairs (residue_space T)).box_parametrization_principle
      (fun a => residue_space.BoundedAdjointLattice T m a ∧ residue_space.FunctionFieldFrameBounds T a) := by
  have := one_le_scale_cube h
  have hβ (β : G.FilteredNilpotentGenerators T.dep) : (G.RationalUltrascale.generator_lattice_pairs T.dep s β : BoundedLatticePairs (residue_space T)).box_parametrization_principle
      (fun a => residue_space.BoundedAdjointLattice T m a ∧ residue_space.FunctionFieldFrameBounds T a) :=
    ⟨compact_chart_frame_bounds h β (abs_le_twice_cube h (by linarith [s.cartan_matrix_a_pos_def])
      (by linarith [h.generated_subring_le])), single_coordinate_frame_bounds h β⟩
  obtain ⟨l⟩ := h.height_parameters.ne
  obtain ⟨β₀, -⟩ := exists_generator_index h.height_parameters l
  unfold G.RationalUltrascale.M
  split
  · next he => exact ((Finset.univ_eq_empty_iff.1 (Finset.toList_eq_nil.1 he)).false β₀).elim
  · exact (BoundedLatticePairs.box_parametrization_cons_iff ..).2 ⟨hβ _, List.forall_mem_map.2 fun β _ => hβ β⟩

private theorem bounded_frame_principle (h : AdmissibleScaleParameters T s m) :
    (G.RationalUltrascale.Pol_101 T.dep s : BoundedLatticePairs (residue_space T)).box_parametrization_principle
      (fun a => residue_space.BoundedAdjointLattice T m a ∧ residue_space.FunctionFieldFrameBounds T a) := by
  have hm := one_le_scale h
  obtain ⟨l⟩ := h.height_parameters.ne
  have : s.ε * s.N ≤ 1 := by nlinarith [h.epsilon_le_one_div_hundred, h.period_index_le_exp, s.ε_pos, s.period_index_pos]
  have := one_le_scale_cube h
  refine ⟨exists_bounded_adjoint_frame h, (BoundedLatticePairs.box_principle_fold ..).2 ⟨local_mean_square_frame_bounds h (fun _ => le_rfl)
    ⟨l, by norm_num⟩ zero_le_one hm, List.forall_mem_map.2 fun β _ => compact_chart_frame_bounds h β ?_⟩⟩
  exact abs_le_twice_cube h (by nlinarith [s.cartan_matrix_a_pos_def, s.ε_pos, s.period_index_pos])
    (by linarith [h.generated_subring_le])

theorem box_parametrization_of_admissible_scale (h : AdmissibleScaleParameters T s m) :
    (G.RationalUltrascale.M T.dep s : BoundedLatticePairs (residue_space T)).box_parametrization_principle
        (fun a => residue_space.BoundedAdjointLattice T m a ∧ residue_space.FunctionFieldFrameBounds T a) ∧
      (G.RationalUltrascale.Pol_101 T.dep s : BoundedLatticePairs (residue_space T)).box_parametrization_principle
        (fun a => residue_space.BoundedAdjointLattice T m a ∧ residue_space.FunctionFieldFrameBounds T a) :=
  ⟨exists_bounded_adjoint_frame h, bounded_frame_principle h⟩

theorem residue_frame_extension_condition_holds : residue_frame_extension_condition := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.jet_submodule_le
  have hfix (a : residue_space T) (ha : residue_space.BoundedAdjointLattice T m a ∧ residue_space.FunctionFieldFrameBounds T a) :
      residue_space.BoundedAdjointLattice T m a ∧ residue_space.residue_fiber T none a :=
    ⟨ha.1, congrArg Prod.snd ha.2.1⟩
  have hM := (exists_bounded_adjoint_frame h).mono hfix
  have hO := (bounded_frame_principle h).mono hfix
  refine BoundedLatticePairs.box_parametrization_principle.is_homogeneous_bind_bihomogeneous (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    obtain ⟨⟨hU, hθ₀, hθ⟩, hz⟩ := hℓ
    exact ⟨⟨hM, entrywise_approx_adjoint_lattice_bound h hU hθ₀ (hθ.trans hk) fun _ => hz, rfl⟩, hO⟩
  | c ω γ =>
    obtain ⟨⟨hω, h_loc_2946, h_loc_18427, hγ⟩, -⟩ := hℓ
    exact ⟨⟨hM, hfix _ (local_mean_square_frame_bounds h hω h_loc_2946 h_loc_18427 (hγ.trans hk))⟩, hO⟩

theorem residue_lattice_approximation_condition_holds : residue_lattice_approximation_condition := by
  intro T s m h z U θ ⟨hU, hθ₀, hθ⟩
  have hfix (a : residue_space T) (ha : residue_space.BoundedAdjointLattice T m a ∧ residue_space.FunctionFieldFrameBounds T a) :
      residue_space.BoundedAdjointLattice T m a ∧ residue_space.residue_fiber T (some z) a :=
    ⟨ha.1, .inr ha.2⟩
  exact ⟨⟨(exists_bounded_adjoint_frame h).mono hfix, entrywise_approx_adjoint_lattice_bound h hU hθ₀ (hθ.trans (by exact_mod_cast h.jet_submodule_le))
    nofun, .inl rfl⟩, (bounded_frame_principle h).mono hfix⟩

end ExplicitBounds_1.determinant_system_condition
