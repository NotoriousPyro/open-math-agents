import OMAReductions.R_mo_423714_R1

-- Credit: @andreafulcheri

theorem OMA.solution : OMA.R_mo_423714_R1.H4 := by
  intro L _ _ hnp
  let S : Submodule ℂ L := Submodule.span ℂ (Set.range fun xy : L × L => ⁅xy.1, xy.2⁆)
  have hS : S < ⊤ := lt_top_iff_ne_top.mpr hnp
  obtain ⟨χ, hχ_ne, hle⟩ := Submodule.exists_le_ker_of_lt_top S hS
  refine ⟨χ, ?_, ?_⟩
  · intro x y
    exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨(x, y), rfl⟩))
  · exact DFunLike.ne_iff.mp hχ_ne
