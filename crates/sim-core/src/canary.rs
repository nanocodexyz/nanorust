use std::sync::atomic::{AtomicU32, Ordering};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Check {
    RustPrograms,
    RustCrates,
    Reducer,
    IrModules,
    Native,
    Encodings,
    Objects,
    StoreKeys,
    Opt,
    Incremental,
    FunctionCache,
    Syntax,
    Export,
    Front,
    Smt,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Canary {
    None,
    SimMiscompilesRelease,
    SimMiscompilesNanorust,
    SimReducerKeepsEverything,
    OptFold,
    OptDce,
    OptCfg,
    OptSroa,
    OptGvn,
    OptInline,
    OptCond,
    OptLicm,
    OptUnroll,
    OptThread,
    OptSroaCopy,
    OptNoAlias,
    OptFill,
    OptClusterIgnoresOverlap,
    OptUnrollSideExitEscapes,
    OptUnrollRelativeOrder,
    FoldBaseEqIgnoresOffset,
    InlineSpecializedSiteIgnored,
    TemplateConstOffByOne,
    TemplateSlotEarlyReuse,
    TemplateKeepIgnoresUses,
    TemplateRedZoneRbpSlots,
    TemplateDebugBackEdgeLiveness,
    StoreKeyIgnoresInput,
    RootPrefixOfLongerDir,
    ManifestDropsEnv,
    ObjectElfSymbolValue,
    Aarch64ExtendOption,
    X86EncodeRexBase,
    AllocatorIgnoresClobbers,
    AllocatorBackEdgeLiveness,
    AllocatorIgnoresInactive,
    AllocatorSkipsClobberRestore,
    VerifyKeepsDurations,
    VerifyIgnoresStdout,
    X86MirrorKeepsDefs,
    X86LayoutFallthrough,
    X86FramelessIncoming,
    X86RbpUnderFramePointer,
    X86LoadFoldPastStore,
    X86VectorConstantHalves,
    X86TailDuplicateFallthrough,
    X86ZextAliasesAnyValue,
    X86StencilHoleOffset,
    X86ForwardWrongTarget,
    X86StencilPinnedWrites,
    Aarch64NeonQBit,
    Aarch64PairRegisters,
    Aarch64CrcPolynomial,
    LocalSkipsGlobalStore,
    LocalInheritsAnyBlock,
    LocalPinsClobbered,
    Aarch64AbsorbsSharedAdd,
    Aarch64CarryBorrowNotInverted,
    Aarch64CarryKeptAcrossClobber,
    Aarch64KernelCarryDropped,
    Aarch64KernelBorrowDropped,
    Aarch64KernelMulCarryDropped,
    Aarch64KernelLtSigned,
    Aarch64KernelEqSkipsLimb,
    Aarch64KernelIsZeroSkipsLimb,
    Aarch64KernelShiftKeepsWide,
    Aarch64KernelSarFillsZero,
    Aarch64KernelFusedFlagInverted,
    Aarch64SelectKeepsInvertedFlags,
    Aarch64LoopPadKeepsFixups,
    KernelDivSkipsAddBack,
    KernelDivSaturatedDigitLow,
    KernelDivPowerMaskKeepsBit,
    KernelDivWordRemainderUnshifted,
    RemoteAcceptsWrongBlob,
    StoreForgetsScriptRuns,
    HostsetFollowsDevDeps,
    JsonSplitsSurrogates,
    JournalIgnoresCtime,
    AsmSibScale,
    X86FrameRealign,
    X86MagicDivide,
    AsmA64PairScale,
    CguSplitKeepsInternal,
    GcIgnoresIncremental,
    MonoCacheSkipsUses,
    DetachedRecordDropsInputs,
    NeutralDigestIgnoresText,
    StoreKeyIgnoresExterns,
    ManifestIgnoresEnv,
    FncacheIgnoresCalleeDecl,
    FnidIgnoresNames,
    LtoFastKeepsUpstreamWeak,
    LtoFastSkipsDataRefs,
    LtoMiniDropsDataDefinitions,
    LtoRootsSkipHelperRelocs,
    MergedBranchSkipsAddend,
    LinkRelativeAddend,
    LinkPatchSkipsTrampolines,
    LinkPatchKeepsChangedFunction,
    LinkPatchKeepsStaleRelocations,
    LinkPatchStaleBuildId,
    LinkPatchNeutralizesNobits,
    SyntaxCallSpan,
    SyntaxLayoutIgnoresColumns,
    SyntaxModuleDirIgnoresParent,
    SyntaxMacroSeparatorAfterLast,
    ExportFieldOffset,
    SyntaxResolveOldestLocal,
    SyntaxFormatArgsNlDropsNewline,
    SyntaxOriginShiftsFragments,
    SyntaxMacroGlobImportIgnored,
    SyntaxResolveCtorKindIgnored,
    SyntaxResolveIgnoresHygiene,
    SyntaxMacroImportBlocksPrelude,
    SyntaxAssertMessageUnbroken,
    SyntaxDependencyMacroSpanShifted,
    SyntaxCrateExpandDropsInherited,
    ExportMirMove,
    ExportStaleRecord,
    ExportRecordNotRestored,
    ExportStaleShard,
    LtoPruneIgnoresKeep,
    OptParallelStaleCost,
    NoopIgnoresTimes,
    FncacheIgnoresImmediates,
    DirectSkipsDependents,
    WorktreeKeepsUnits,
    RunIgnoresShape,
    LowerShardKeepsLocal,
    FrontOverflowUnchecked,
    VerifyParallelLastError,
    BinaryLosesMemflags,
    FrontDropIgnoresMoves,
    AssertIgnoresUnwind,
    BackendParallelOrder,
    OptSroaAliasBounds,
    OptCopyFactCallArg,
    OptMagicDivide,
    OptFoldCompareWrap,
    LtoCrossCguIcfSpec,
    RegallocEdgeMoveCycle,
    IncrMultiCrateDepGraph,
    Aarch64PairWindowAlias,
    Aarch64ColdBlockFallthrough,
    BackendShardStealSkip,
    OptLoopUnrollVectorThread,
    RegallocRematLiveRangeSplit,
    ArchiveIcfLinkerGc,
    MultiCrateRlibLivePatch,
    BecomePlainCall,
    FlightIgnoresBusy,
    FlightWaitsUnbounded,
    FlightKeepsStaleLease,
    FlightNeverBreaks,
    FlightRecompilesCoalesced,
    FlightRestoresOtherManifest,
    FlightNestedWaits,
    RemoteBatchAcceptsTruncated,
    RemoteBatchIgnoresBounds,
    RemoteBatchIgnoresTrailing,
    RemoteBatchDropsStatus,
    RemoteBatchPacksOverBudget,
    RemoteShardIgnoresKey,
    RemoteShardByPosition,
    TierSkipsCoalescing,
    TierStoresUnchecked,
    RelocateAcceptsTokenText,
    RootsHeldSkipsHome,
    ScriptTreeLosesSlash,
    ScriptRootsDropHome,
    MeetTwoLiveHolders,
    MeetLeaseNeverExpires,
    MeetRecompilesUploaded,
    MeetReleasesBeforeUpload,
    MeetWaitsUnbounded,
    MeetSerializesMisses,
    NodeStartsUnlocked,
    NodeRestartsNever,
    NodeIgnoresStamp,
    NodeNoFallback,
    NodeExitDropsForwards,
    CasManifestOrderWrong,
    CasByteAccountingDrift,
    CasEvictsPinnedEntry,
    FrontParallelOrderDrift,
    OptParallelOrderDrift,
    CasHotCacheGhostEntry,
    CasHotCacheBudgetExceeded,
    CasKeepAliveStaleReuse,
    CasKeepAlivePoolOverflow,
    StoreLz4CorruptLength,
    TargetConfigDropsFeatures,
    Aarch64XarRotation,
    AsmA64FcvtTypes,
    Aarch64PreserveNoneOrder,
    Aarch64PreserveNoneSaves,
    LocalAllocatorUsedSkipsClobbers,
    DarwinCompactLsdaBit,
    Aarch64DarwinI128EvenPair,
    X86PreserveNoneNarrowArgs,
    PreserveMostSaves,
    X86PreserveMostReturnSaved,
    NativeLateFailureSkipsRerun,
    FoldPtrWordLoadKeepsIndirect,
    ColdAlwaysInlineMarksCaller,
    FoldSelectKeepsAddressCondition,
    EarlyCfgSkipsFold,
    InlinePrunedSiteIgnored,
    MemcmpSkipsBranchUse,
    FoldKeepsEdgeDecidedSelect,
    FoldKeepsPtrDelta,
    CondIgnoresNonzeroRange,
    AllocatorReloadKeepsClobbered,
    SimplifySkipsUnroll,
    GvnPreIgnoresJoinStores,
    FoldDropsTrappingEdge,
    Simd64HighLane,
    FoldConstLaneIgnoresIndex,
    Aarch64CasLseComparesClobbered,
    OptSinkCompareAfterUse,
    Aarch64LseRmwSkipsAdjust,
    Aarch64FlagAddIgnoresAddend,
    OptThreadExtremeIgnoresOrder,
    Aarch64NarrowShiftSkipsMask,
    X86ByteShiftSkipsMask,
    OptMinMaxIgnoresBias,
    FoldReduceSkipsLane,
    Aarch64ReduceUnsignedAsSigned,
    X86ReduceSkipsStep,
    Aarch64HeldConstantDropped,
    Aarch64InlineMoveGrouped,
    SimplifyUnrollsByteLoop,
    Aarch64ChainDropsSharedBlock,
    OptSroaSplitsFloatWord,
    OptByteScanSkipsPeel,
    OptCoalesceIgnoresSourceReach,
    OptCoalesceDropsDestOffset,
}

impl Check {
    pub const ALL: &[Check] = &[
        Check::RustPrograms,
        Check::RustCrates,
        Check::Reducer,
        Check::IrModules,
        Check::Native,
        Check::Encodings,
        Check::Objects,
        Check::StoreKeys,
        Check::Opt,
        Check::Incremental,
        Check::FunctionCache,
        Check::Syntax,
        Check::Export,
        Check::Front,
        Check::Smt,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Check::RustPrograms => "rust",
            Check::RustCrates => "crates",
            Check::Reducer => "reducer",
            Check::IrModules => "ir",
            Check::Native => "native",
            Check::Encodings => "encodings",
            Check::Objects => "objects",
            Check::StoreKeys => "keys",
            Check::Opt => "opt",
            Check::Incremental => "incr",
            Check::FunctionCache => "fncache",
            Check::Syntax => "syntax",
            Check::Export => "export",
            Check::Front => "front",
            Check::Smt => "smt",
        }
    }

    pub fn from_name(name: &str) -> Option<Check> {
        Check::ALL.iter().copied().find(|check| check.name() == name)
    }
}

impl Canary {
    pub const PLANTED: &[Canary] = &[
        Canary::SimMiscompilesRelease,
        Canary::SimMiscompilesNanorust,
        Canary::SimReducerKeepsEverything,
        Canary::OptFold,
        Canary::OptDce,
        Canary::OptCfg,
        Canary::OptSroa,
        Canary::OptGvn,
        Canary::OptInline,
        Canary::OptCond,
        Canary::OptLicm,
        Canary::OptUnroll,
        Canary::OptThread,
        Canary::OptSroaCopy,
        Canary::OptNoAlias,
        Canary::OptFill,
        Canary::OptClusterIgnoresOverlap,
        Canary::OptUnrollSideExitEscapes,
        Canary::OptUnrollRelativeOrder,
        Canary::FoldBaseEqIgnoresOffset,
        Canary::InlineSpecializedSiteIgnored,
        Canary::TemplateConstOffByOne,
        Canary::TemplateSlotEarlyReuse,
        Canary::TemplateKeepIgnoresUses,
        Canary::TemplateRedZoneRbpSlots,
        Canary::TemplateDebugBackEdgeLiveness,
        Canary::StoreKeyIgnoresInput,
        Canary::RootPrefixOfLongerDir,
        Canary::ManifestDropsEnv,
        Canary::ObjectElfSymbolValue,
        Canary::Aarch64ExtendOption,
        Canary::X86EncodeRexBase,
        Canary::AllocatorIgnoresClobbers,
        Canary::AllocatorBackEdgeLiveness,
        Canary::AllocatorIgnoresInactive,
        Canary::AllocatorSkipsClobberRestore,
        Canary::VerifyKeepsDurations,
        Canary::VerifyIgnoresStdout,
        Canary::X86MirrorKeepsDefs,
        Canary::X86LayoutFallthrough,
        Canary::X86FramelessIncoming,
        Canary::X86RbpUnderFramePointer,
        Canary::X86LoadFoldPastStore,
        Canary::X86VectorConstantHalves,
        Canary::X86TailDuplicateFallthrough,
        Canary::X86ZextAliasesAnyValue,
        Canary::X86StencilHoleOffset,
        Canary::X86ForwardWrongTarget,
        Canary::X86StencilPinnedWrites,
        Canary::Aarch64NeonQBit,
        Canary::Aarch64PairRegisters,
        Canary::Aarch64CrcPolynomial,
        Canary::LocalSkipsGlobalStore,
        Canary::LocalInheritsAnyBlock,
        Canary::LocalPinsClobbered,
        Canary::Aarch64AbsorbsSharedAdd,
        Canary::Aarch64CarryBorrowNotInverted,
        Canary::Aarch64CarryKeptAcrossClobber,
        Canary::Aarch64KernelCarryDropped,
        Canary::Aarch64KernelBorrowDropped,
        Canary::Aarch64KernelMulCarryDropped,
        Canary::Aarch64KernelLtSigned,
        Canary::Aarch64KernelEqSkipsLimb,
        Canary::Aarch64KernelIsZeroSkipsLimb,
        Canary::Aarch64KernelShiftKeepsWide,
        Canary::Aarch64KernelSarFillsZero,
        Canary::Aarch64KernelFusedFlagInverted,
        Canary::Aarch64SelectKeepsInvertedFlags,
        Canary::Aarch64LoopPadKeepsFixups,
        Canary::KernelDivSkipsAddBack,
        Canary::KernelDivSaturatedDigitLow,
        Canary::KernelDivPowerMaskKeepsBit,
        Canary::KernelDivWordRemainderUnshifted,
        Canary::RemoteAcceptsWrongBlob,
        Canary::StoreForgetsScriptRuns,
        Canary::HostsetFollowsDevDeps,
        Canary::JsonSplitsSurrogates,
        Canary::JournalIgnoresCtime,
        Canary::AsmSibScale,
        Canary::X86FrameRealign,
        Canary::X86MagicDivide,
        Canary::AsmA64PairScale,
        Canary::CguSplitKeepsInternal,
        Canary::GcIgnoresIncremental,
        Canary::MonoCacheSkipsUses,
        Canary::DetachedRecordDropsInputs,
        Canary::NeutralDigestIgnoresText,
        Canary::StoreKeyIgnoresExterns,
        Canary::ManifestIgnoresEnv,
        Canary::FncacheIgnoresCalleeDecl,
        Canary::FnidIgnoresNames,
        Canary::LtoFastKeepsUpstreamWeak,
        Canary::LtoFastSkipsDataRefs,
        Canary::LtoMiniDropsDataDefinitions,
        Canary::LtoRootsSkipHelperRelocs,
        Canary::MergedBranchSkipsAddend,
        Canary::LinkRelativeAddend,
        Canary::LinkPatchSkipsTrampolines,
        Canary::LinkPatchKeepsChangedFunction,
        Canary::LinkPatchKeepsStaleRelocations,
        Canary::LinkPatchStaleBuildId,
        Canary::LinkPatchNeutralizesNobits,
        Canary::SyntaxCallSpan,
        Canary::SyntaxLayoutIgnoresColumns,
        Canary::SyntaxModuleDirIgnoresParent,
        Canary::SyntaxMacroSeparatorAfterLast,
        Canary::ExportFieldOffset,
        Canary::SyntaxResolveOldestLocal,
        Canary::SyntaxFormatArgsNlDropsNewline,
        Canary::SyntaxOriginShiftsFragments,
        Canary::SyntaxMacroGlobImportIgnored,
        Canary::SyntaxResolveCtorKindIgnored,
        Canary::SyntaxResolveIgnoresHygiene,
        Canary::SyntaxMacroImportBlocksPrelude,
        Canary::SyntaxAssertMessageUnbroken,
        Canary::SyntaxDependencyMacroSpanShifted,
        Canary::SyntaxCrateExpandDropsInherited,
        Canary::ExportMirMove,
        Canary::ExportStaleRecord,
        Canary::ExportRecordNotRestored,
        Canary::ExportStaleShard,
        Canary::LtoPruneIgnoresKeep,
        Canary::OptParallelStaleCost,
        Canary::NoopIgnoresTimes,
        Canary::FncacheIgnoresImmediates,
        Canary::DirectSkipsDependents,
        Canary::WorktreeKeepsUnits,
        Canary::RunIgnoresShape,
        Canary::LowerShardKeepsLocal,
        Canary::FrontOverflowUnchecked,
        Canary::VerifyParallelLastError,
        Canary::BinaryLosesMemflags,
        Canary::FrontDropIgnoresMoves,
        Canary::AssertIgnoresUnwind,
        Canary::BackendParallelOrder,
        Canary::OptSroaAliasBounds,
        Canary::OptCopyFactCallArg,
        Canary::OptMagicDivide,
        Canary::OptFoldCompareWrap,
        Canary::LtoCrossCguIcfSpec,
        Canary::RegallocEdgeMoveCycle,
        Canary::IncrMultiCrateDepGraph,
        Canary::Aarch64PairWindowAlias,
        Canary::Aarch64ColdBlockFallthrough,
        Canary::BackendShardStealSkip,
        Canary::OptLoopUnrollVectorThread,
        Canary::RegallocRematLiveRangeSplit,
        Canary::ArchiveIcfLinkerGc,
        Canary::MultiCrateRlibLivePatch,
        Canary::BecomePlainCall,
        Canary::FlightIgnoresBusy,
        Canary::FlightWaitsUnbounded,
        Canary::FlightKeepsStaleLease,
        Canary::FlightNeverBreaks,
        Canary::FlightRecompilesCoalesced,
        Canary::FlightRestoresOtherManifest,
        Canary::FlightNestedWaits,
        Canary::RemoteBatchAcceptsTruncated,
        Canary::RemoteBatchIgnoresBounds,
        Canary::RemoteBatchIgnoresTrailing,
        Canary::RemoteBatchDropsStatus,
        Canary::RemoteBatchPacksOverBudget,
        Canary::RemoteShardIgnoresKey,
        Canary::RemoteShardByPosition,
        Canary::TierSkipsCoalescing,
        Canary::TierStoresUnchecked,
        Canary::RelocateAcceptsTokenText,
        Canary::RootsHeldSkipsHome,
        Canary::ScriptTreeLosesSlash,
        Canary::ScriptRootsDropHome,
        Canary::MeetTwoLiveHolders,
        Canary::MeetLeaseNeverExpires,
        Canary::MeetRecompilesUploaded,
        Canary::MeetReleasesBeforeUpload,
        Canary::MeetWaitsUnbounded,
        Canary::MeetSerializesMisses,
        Canary::NodeStartsUnlocked,
        Canary::NodeRestartsNever,
        Canary::NodeIgnoresStamp,
        Canary::NodeNoFallback,
        Canary::NodeExitDropsForwards,
        Canary::CasManifestOrderWrong,
        Canary::CasByteAccountingDrift,
        Canary::CasEvictsPinnedEntry,
        Canary::FrontParallelOrderDrift,
        Canary::OptParallelOrderDrift,
        Canary::CasHotCacheGhostEntry,
        Canary::CasHotCacheBudgetExceeded,
        Canary::CasKeepAliveStaleReuse,
        Canary::CasKeepAlivePoolOverflow,
        Canary::StoreLz4CorruptLength,
        Canary::TargetConfigDropsFeatures,
        Canary::Aarch64XarRotation,
        Canary::AsmA64FcvtTypes,
        Canary::Aarch64PreserveNoneOrder,
        Canary::Aarch64PreserveNoneSaves,
        Canary::LocalAllocatorUsedSkipsClobbers,
        Canary::DarwinCompactLsdaBit,
        Canary::Aarch64DarwinI128EvenPair,
        Canary::X86PreserveNoneNarrowArgs,
        Canary::PreserveMostSaves,
        Canary::X86PreserveMostReturnSaved,
        Canary::NativeLateFailureSkipsRerun,
        Canary::FoldPtrWordLoadKeepsIndirect,
        Canary::ColdAlwaysInlineMarksCaller,
        Canary::FoldSelectKeepsAddressCondition,
        Canary::EarlyCfgSkipsFold,
        Canary::InlinePrunedSiteIgnored,
        Canary::MemcmpSkipsBranchUse,
        Canary::FoldKeepsEdgeDecidedSelect,
        Canary::FoldKeepsPtrDelta,
        Canary::CondIgnoresNonzeroRange,
        Canary::AllocatorReloadKeepsClobbered,
        Canary::SimplifySkipsUnroll,
        Canary::GvnPreIgnoresJoinStores,
        Canary::FoldDropsTrappingEdge,
        Canary::Simd64HighLane,
        Canary::FoldConstLaneIgnoresIndex,
        Canary::Aarch64CasLseComparesClobbered,
        Canary::OptSinkCompareAfterUse,
        Canary::Aarch64LseRmwSkipsAdjust,
        Canary::Aarch64FlagAddIgnoresAddend,
        Canary::OptThreadExtremeIgnoresOrder,
        Canary::Aarch64NarrowShiftSkipsMask,
        Canary::X86ByteShiftSkipsMask,
        Canary::OptMinMaxIgnoresBias,
        Canary::FoldReduceSkipsLane,
        Canary::Aarch64ReduceUnsignedAsSigned,
        Canary::X86ReduceSkipsStep,
        Canary::Aarch64HeldConstantDropped,
        Canary::Aarch64InlineMoveGrouped,
        Canary::SimplifyUnrollsByteLoop,
        Canary::Aarch64ChainDropsSharedBlock,
        Canary::OptSroaSplitsFloatWord,
        Canary::OptByteScanSkipsPeel,
        Canary::OptCoalesceIgnoresSourceReach,
        Canary::OptCoalesceDropsDestOffset,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Canary::None => "none",
            Canary::FrontOverflowUnchecked => "front-overflow-unchecked",
            Canary::FrontDropIgnoresMoves => "front-drop-ignores-moves",
            Canary::SyntaxCallSpan => "syntax-call-span",
            Canary::SyntaxLayoutIgnoresColumns => "syntax-layout-ignores-columns",
            Canary::SyntaxModuleDirIgnoresParent => "syntax-module-dir-ignores-parent",
            Canary::SyntaxMacroSeparatorAfterLast => "syntax-macro-separator-after-last",
            Canary::ExportFieldOffset => "export-field-offset",
            Canary::SyntaxResolveOldestLocal => "syntax-resolve-oldest-local",
            Canary::SyntaxFormatArgsNlDropsNewline => "syntax-format-args-nl-drops-newline",
            Canary::SyntaxOriginShiftsFragments => "syntax-origin-shifts-fragments",
            Canary::SyntaxMacroGlobImportIgnored => "syntax-macro-glob-import-ignored",
            Canary::SyntaxResolveCtorKindIgnored => "syntax-resolve-ctor-kind-ignored",
            Canary::SyntaxResolveIgnoresHygiene => "syntax-resolve-ignores-hygiene",
            Canary::SyntaxMacroImportBlocksPrelude => "syntax-macro-import-blocks-prelude",
            Canary::SyntaxAssertMessageUnbroken => "syntax-assert-message-unbroken",
            Canary::SyntaxDependencyMacroSpanShifted => "syntax-dependency-macro-span-shifted",
            Canary::SyntaxCrateExpandDropsInherited => "syntax-crate-expand-drops-inherited",
            Canary::ExportMirMove => "export-mir-move",
            Canary::ExportStaleRecord => "export-stale-record",
            Canary::ExportRecordNotRestored => "export-record-not-restored",
            Canary::ExportStaleShard => "export-stale-shard",
            Canary::SimMiscompilesRelease => "sim-miscompiles-release",
            Canary::SimMiscompilesNanorust => "sim-miscompiles-nanorust",
            Canary::SimReducerKeepsEverything => "sim-reducer-keeps-everything",
            Canary::OptFold => "opt-fold",
            Canary::OptDce => "opt-dce",
            Canary::OptCfg => "opt-cfg",
            Canary::OptSroa => "opt-sroa",
            Canary::OptGvn => "opt-gvn",
            Canary::OptInline => "opt-inline",
            Canary::OptCond => "opt-cond",
            Canary::OptLicm => "opt-licm",
            Canary::OptUnroll => "opt-unroll",
            Canary::OptThread => "opt-thread",
            Canary::OptSroaCopy => "opt-sroa-copy",
            Canary::OptNoAlias => "opt-noalias",
            Canary::OptFill => "opt-fill",
            Canary::OptClusterIgnoresOverlap => "opt-cluster-ignores-overlap",
            Canary::OptUnrollSideExitEscapes => "opt-unroll-side-exit-escapes",
            Canary::OptUnrollRelativeOrder => "opt-unroll-relative-order",
            Canary::FoldBaseEqIgnoresOffset => "fold-base-eq-ignores-offset",
            Canary::InlineSpecializedSiteIgnored => "inline-specialized-site-ignored",
            Canary::TemplateConstOffByOne => "template-const-off-by-one",
            Canary::TemplateSlotEarlyReuse => "template-slot-early-reuse",
            Canary::TemplateKeepIgnoresUses => "template-keep-ignores-uses",
            Canary::TemplateRedZoneRbpSlots => "template-red-zone-rbp-slots",
            Canary::TemplateDebugBackEdgeLiveness => "template-debug-back-edge-liveness",
            Canary::StoreKeyIgnoresInput => "store-key-ignores-input",
            Canary::RootPrefixOfLongerDir => "root-prefix-of-longer-dir",
            Canary::ManifestDropsEnv => "manifest-drops-env",
            Canary::ObjectElfSymbolValue => "object-elf-symbol-value",
            Canary::Aarch64ExtendOption => "aarch64-extend-option",
            Canary::X86EncodeRexBase => "x86-encode-rex-base",
            Canary::AllocatorIgnoresClobbers => "allocator-ignores-clobbers",
            Canary::AllocatorBackEdgeLiveness => "allocator-back-edge-liveness",
            Canary::AllocatorIgnoresInactive => "allocator-ignores-inactive",
            Canary::AllocatorSkipsClobberRestore => "allocator-skips-clobber-restore",
            Canary::VerifyKeepsDurations => "verify-keeps-durations",
            Canary::VerifyIgnoresStdout => "verify-ignores-stdout",
            Canary::X86MirrorKeepsDefs => "x86-mirror-keeps-defs",
            Canary::X86LayoutFallthrough => "x86-layout-fallthrough",
            Canary::X86FramelessIncoming => "x86-frameless-incoming",
            Canary::X86RbpUnderFramePointer => "x86-rbp-under-frame-pointer",
            Canary::X86LoadFoldPastStore => "x86-load-fold-past-store",
            Canary::X86VectorConstantHalves => "x86-vector-constant-halves",
            Canary::X86TailDuplicateFallthrough => "x86-tail-duplicate-fallthrough",
            Canary::X86ZextAliasesAnyValue => "x86-zext-aliases-any-value",
            Canary::X86StencilHoleOffset => "x86-stencil-hole-offset",
            Canary::X86ForwardWrongTarget => "x86-forward-wrong-target",
            Canary::X86StencilPinnedWrites => "x86-stencil-pinned-writes",
            Canary::Aarch64NeonQBit => "aarch64-neon-q-bit",
            Canary::Aarch64PairRegisters => "aarch64-pair-registers",
            Canary::Aarch64CrcPolynomial => "aarch64-crc-polynomial",
            Canary::LocalSkipsGlobalStore => "local-skips-global-store",
            Canary::LocalInheritsAnyBlock => "local-inherits-any-block",
            Canary::LocalPinsClobbered => "local-pins-clobbered",
            Canary::Aarch64AbsorbsSharedAdd => "aarch64-absorbs-shared-add",
            Canary::Aarch64CarryBorrowNotInverted => "aarch64-carry-borrow-not-inverted",
            Canary::Aarch64CarryKeptAcrossClobber => "aarch64-carry-kept-across-clobber",
            Canary::Aarch64KernelCarryDropped => "aarch64-kernel-carry-dropped",
            Canary::Aarch64KernelBorrowDropped => "aarch64-kernel-borrow-dropped",
            Canary::Aarch64KernelMulCarryDropped => "aarch64-kernel-mul-carry-dropped",
            Canary::Aarch64KernelLtSigned => "aarch64-kernel-lt-signed",
            Canary::Aarch64KernelEqSkipsLimb => "aarch64-kernel-eq-skips-limb",
            Canary::Aarch64KernelIsZeroSkipsLimb => "aarch64-kernel-is-zero-skips-limb",
            Canary::Aarch64KernelShiftKeepsWide => "aarch64-kernel-shift-keeps-wide",
            Canary::Aarch64KernelSarFillsZero => "aarch64-kernel-sar-fills-zero",
            Canary::Aarch64KernelFusedFlagInverted => "aarch64-kernel-fused-flag-inverted",
            Canary::Aarch64SelectKeepsInvertedFlags => "aarch64-select-keeps-inverted-flags",
            Canary::Aarch64LoopPadKeepsFixups => "aarch64-loop-pad-keeps-fixups",
            Canary::KernelDivSkipsAddBack => "kernel-div-skips-add-back",
            Canary::KernelDivSaturatedDigitLow => "kernel-div-saturated-digit-low",
            Canary::KernelDivPowerMaskKeepsBit => "kernel-div-power-mask-keeps-bit",
            Canary::KernelDivWordRemainderUnshifted => "kernel-div-word-remainder-unshifted",
            Canary::RemoteAcceptsWrongBlob => "remote-accepts-wrong-blob",
            Canary::StoreForgetsScriptRuns => "store-forgets-script-runs",
            Canary::HostsetFollowsDevDeps => "hostset-follows-dev-deps",
            Canary::JsonSplitsSurrogates => "json-splits-surrogates",
            Canary::JournalIgnoresCtime => "journal-ignores-ctime",
            Canary::AsmSibScale => "asm-sib-scale",
            Canary::AssertIgnoresUnwind => "assert-ignores-unwind",
            Canary::X86FrameRealign => "x86-frame-realign",
            Canary::X86MagicDivide => "x86-magic-divide",
            Canary::StoreKeyIgnoresExterns => "store-key-ignores-externs",
            Canary::ManifestIgnoresEnv => "manifest-ignores-env",
            Canary::NoopIgnoresTimes => "noop-ignores-times",
            Canary::FncacheIgnoresImmediates => "fncache-ignores-immediates",
            Canary::DirectSkipsDependents => "direct-skips-dependents",
            Canary::WorktreeKeepsUnits => "worktree-keeps-units",
            Canary::RunIgnoresShape => "run-ignores-shape",
            Canary::AsmA64PairScale => "asm-a64-pair-scale",
            Canary::CguSplitKeepsInternal => "cgu-split-keeps-internal",
            Canary::GcIgnoresIncremental => "gc-ignores-incremental",
            Canary::FncacheIgnoresCalleeDecl => "fncache-ignores-callee-decl",
            Canary::FnidIgnoresNames => "fnid-ignores-names",
            Canary::LtoFastKeepsUpstreamWeak => "lto-fast-keeps-upstream-weak",
            Canary::LtoFastSkipsDataRefs => "lto-fast-skips-data-refs",
            Canary::LtoMiniDropsDataDefinitions => "lto-mini-drops-data-definitions",
            Canary::LtoRootsSkipHelperRelocs => "lto-roots-skip-helper-relocs",
            Canary::MergedBranchSkipsAddend => "merged-branch-skips-addend",
            Canary::LinkRelativeAddend => "link-relative-addend",
            Canary::LinkPatchSkipsTrampolines => "link-patch-skips-trampolines",
            Canary::LinkPatchKeepsChangedFunction => "link-patch-keeps-changed-function",
            Canary::LinkPatchKeepsStaleRelocations => "link-patch-keeps-stale-relocations",
            Canary::LinkPatchStaleBuildId => "link-patch-stale-build-id",
            Canary::LinkPatchNeutralizesNobits => "link-patch-neutralizes-nobits",
            Canary::MonoCacheSkipsUses => "mono-cache-skips-uses",
            Canary::LtoPruneIgnoresKeep => "lto-prune-ignores-keep",
            Canary::OptParallelStaleCost => "opt-parallel-stale-cost",
            Canary::DetachedRecordDropsInputs => "detached-record-drops-inputs",
            Canary::LowerShardKeepsLocal => "lower-shard-keeps-local",
            Canary::NeutralDigestIgnoresText => "neutral-digest-ignores-text",
            Canary::VerifyParallelLastError => "verify-parallel-last-error",
            Canary::BinaryLosesMemflags => "binary-loses-memflags",
            Canary::BackendParallelOrder => "backend-parallel-order",
            Canary::OptSroaAliasBounds => "opt-sroa-alias-bounds",
            Canary::OptCopyFactCallArg => "opt-copy-fact-call-arg",
            Canary::OptMagicDivide => "opt-magic-divide",
            Canary::OptFoldCompareWrap => "opt-fold-compare-wrap",
            Canary::LtoCrossCguIcfSpec => "lto-cross-cgu-icf-spec",
            Canary::RegallocEdgeMoveCycle => "regalloc-edge-move-cycle",
            Canary::IncrMultiCrateDepGraph => "incr-multi-crate-dep-graph",
            Canary::Aarch64PairWindowAlias => "aarch64-pair-window-alias",
            Canary::Aarch64ColdBlockFallthrough => "aarch64-cold-block-fallthrough",
            Canary::BackendShardStealSkip => "backend-shard-steal-skip",
            Canary::OptLoopUnrollVectorThread => "opt-loop-unroll-vector-thread",
            Canary::RegallocRematLiveRangeSplit => "regalloc-remat-live-range-split",
            Canary::ArchiveIcfLinkerGc => "archive-icf-linker-gc",
            Canary::MultiCrateRlibLivePatch => "multi-crate-rlib-live-patch",
            Canary::BecomePlainCall => "become-plain-call",
            Canary::FlightIgnoresBusy => "flight-ignores-busy",
            Canary::FlightWaitsUnbounded => "flight-waits-unbounded",
            Canary::FlightKeepsStaleLease => "flight-keeps-stale-lease",
            Canary::FlightNeverBreaks => "flight-never-breaks",
            Canary::FlightRecompilesCoalesced => "flight-recompiles-coalesced",
            Canary::FlightRestoresOtherManifest => "flight-restores-other-manifest",
            Canary::FlightNestedWaits => "flight-nested-waits",
            Canary::RemoteBatchAcceptsTruncated => "remote-batch-accepts-truncated",
            Canary::RemoteBatchIgnoresBounds => "remote-batch-ignores-bounds",
            Canary::RemoteBatchIgnoresTrailing => "remote-batch-ignores-trailing",
            Canary::RemoteBatchDropsStatus => "remote-batch-drops-status",
            Canary::RemoteBatchPacksOverBudget => "remote-batch-packs-over-budget",
            Canary::RemoteShardIgnoresKey => "remote-shard-ignores-key",
            Canary::RemoteShardByPosition => "remote-shard-by-position",
            Canary::TierSkipsCoalescing => "tier-skips-coalescing",
            Canary::TierStoresUnchecked => "tier-stores-unchecked",
            Canary::RelocateAcceptsTokenText => "relocate-accepts-token-text",
            Canary::RootsHeldSkipsHome => "roots-held-skips-home",
            Canary::ScriptTreeLosesSlash => "script-tree-loses-slash",
            Canary::ScriptRootsDropHome => "script-roots-drop-home",
            Canary::MeetTwoLiveHolders => "meet-two-live-holders",
            Canary::MeetLeaseNeverExpires => "meet-lease-never-expires",
            Canary::MeetRecompilesUploaded => "meet-recompiles-uploaded",
            Canary::MeetReleasesBeforeUpload => "meet-releases-before-upload",
            Canary::MeetWaitsUnbounded => "meet-waits-unbounded",
            Canary::MeetSerializesMisses => "meet-serializes-misses",
            Canary::NodeStartsUnlocked => "node-starts-unlocked",
            Canary::NodeRestartsNever => "node-restarts-never",
            Canary::NodeIgnoresStamp => "node-ignores-stamp",
            Canary::NodeNoFallback => "node-no-fallback",
            Canary::NodeExitDropsForwards => "node-exit-drops-forwards",
            Canary::CasManifestOrderWrong => "cas-manifest-order-wrong",
            Canary::CasByteAccountingDrift => "cas-byte-accounting-drift",
            Canary::CasEvictsPinnedEntry => "cas-evicts-pinned-entry",
            Canary::FrontParallelOrderDrift => "front-parallel-order-drift",
            Canary::OptParallelOrderDrift => "opt-parallel-order-drift",
            Canary::CasHotCacheGhostEntry => "cas-hot-cache-ghost-entry",
            Canary::CasHotCacheBudgetExceeded => "cas-hot-cache-budget-exceeded",
            Canary::CasKeepAliveStaleReuse => "cas-keep-alive-stale-reuse",
            Canary::CasKeepAlivePoolOverflow => "cas-keep-alive-pool-overflow",
            Canary::StoreLz4CorruptLength => "store-lz4-corrupt-length",
            Canary::TargetConfigDropsFeatures => "target-config-drops-features",
            Canary::Aarch64XarRotation => "aarch64-xar-rotation",
            Canary::AsmA64FcvtTypes => "asm-a64-fcvt-types",
            Canary::Aarch64PreserveNoneOrder => "aarch64-preserve-none-order",
            Canary::Aarch64PreserveNoneSaves => "aarch64-preserve-none-saves",
            Canary::LocalAllocatorUsedSkipsClobbers => "local-allocator-used-skips-clobbers",
            Canary::DarwinCompactLsdaBit => "darwin-compact-lsda-bit",
            Canary::Aarch64DarwinI128EvenPair => "aarch64-darwin-i128-even-pair",
            Canary::X86PreserveNoneNarrowArgs => "x86-preserve-none-narrow-args",
            Canary::PreserveMostSaves => "preserve-most-saves",
            Canary::X86PreserveMostReturnSaved => "x86-preserve-most-return-saved",
            Canary::NativeLateFailureSkipsRerun => "native-late-failure-skips-rerun",
            Canary::FoldPtrWordLoadKeepsIndirect => "fold-ptr-word-load-keeps-indirect",
            Canary::ColdAlwaysInlineMarksCaller => "cold-always-inline-marks-caller",
            Canary::FoldSelectKeepsAddressCondition => "fold-select-keeps-address-condition",
            Canary::EarlyCfgSkipsFold => "early-cfg-skips-fold",
            Canary::InlinePrunedSiteIgnored => "inline-pruned-site-ignored",
            Canary::MemcmpSkipsBranchUse => "memcmp-skips-branch-use",
            Canary::FoldKeepsEdgeDecidedSelect => "fold-keeps-edge-decided-select",
            Canary::FoldKeepsPtrDelta => "fold-keeps-ptr-delta",
            Canary::CondIgnoresNonzeroRange => "cond-ignores-nonzero-range",
            Canary::AllocatorReloadKeepsClobbered => "allocator-reload-keeps-clobbered",
            Canary::SimplifySkipsUnroll => "simplify-skips-unroll",
            Canary::GvnPreIgnoresJoinStores => "gvn-pre-ignores-join-stores",
            Canary::FoldDropsTrappingEdge => "fold-drops-trapping-edge",
            Canary::Simd64HighLane => "simd64-high-lane",
            Canary::FoldConstLaneIgnoresIndex => "fold-const-lane-ignores-index",
            Canary::Aarch64CasLseComparesClobbered => "aarch64-cas-lse-compares-clobbered",
            Canary::OptSinkCompareAfterUse => "opt-sink-compare-after-use",
            Canary::Aarch64LseRmwSkipsAdjust => "aarch64-lse-rmw-skips-adjust",
            Canary::Aarch64FlagAddIgnoresAddend => "aarch64-flag-add-ignores-addend",
            Canary::OptThreadExtremeIgnoresOrder => "opt-thread-extreme-ignores-order",
            Canary::Aarch64NarrowShiftSkipsMask => "aarch64-narrow-shift-skips-mask",
            Canary::X86ByteShiftSkipsMask => "x86-byte-shift-skips-mask",
            Canary::OptMinMaxIgnoresBias => "opt-min-max-ignores-bias",
            Canary::FoldReduceSkipsLane => "fold-reduce-skips-lane",
            Canary::Aarch64ReduceUnsignedAsSigned => "aarch64-reduce-unsigned-as-signed",
            Canary::X86ReduceSkipsStep => "x86-reduce-skips-step",
            Canary::Aarch64HeldConstantDropped => "aarch64-held-constant-dropped",
            Canary::Aarch64InlineMoveGrouped => "aarch64-inline-move-grouped",
            Canary::SimplifyUnrollsByteLoop => "simplify-unrolls-byte-loop",
            Canary::Aarch64ChainDropsSharedBlock => "aarch64-chain-drops-shared-block",
            Canary::OptSroaSplitsFloatWord => "opt-sroa-splits-float-word",
            Canary::OptByteScanSkipsPeel => "opt-byte-scan-skips-peel",
            Canary::OptCoalesceIgnoresSourceReach => "opt-coalesce-ignores-source-reach",
            Canary::OptCoalesceDropsDestOffset => "opt-coalesce-drops-dest-offset",
        }
    }

    pub fn check(self) -> Check {
        match self {
            Canary::None => unreachable!("no planted bug"),
            Canary::SimMiscompilesRelease
            | Canary::SimMiscompilesNanorust
            | Canary::X86ForwardWrongTarget
            | Canary::CguSplitKeepsInternal
            | Canary::LinkRelativeAddend
            | Canary::LinkPatchSkipsTrampolines
            | Canary::LinkPatchKeepsChangedFunction
            | Canary::LinkPatchKeepsStaleRelocations
            | Canary::LinkPatchStaleBuildId
            | Canary::LinkPatchNeutralizesNobits
            | Canary::LowerShardKeepsLocal
            | Canary::TemplateSlotEarlyReuse
            | Canary::TemplateKeepIgnoresUses
            | Canary::TemplateRedZoneRbpSlots => Check::RustPrograms,
            Canary::SyntaxCallSpan
            | Canary::SyntaxLayoutIgnoresColumns
            | Canary::SyntaxModuleDirIgnoresParent
            | Canary::SyntaxMacroSeparatorAfterLast
            | Canary::SyntaxResolveOldestLocal
            | Canary::SyntaxFormatArgsNlDropsNewline
            | Canary::SyntaxOriginShiftsFragments
            | Canary::SyntaxMacroGlobImportIgnored
            | Canary::SyntaxResolveCtorKindIgnored
            | Canary::SyntaxResolveIgnoresHygiene
            | Canary::SyntaxMacroImportBlocksPrelude
            | Canary::SyntaxAssertMessageUnbroken
            | Canary::SyntaxDependencyMacroSpanShifted
            | Canary::SyntaxCrateExpandDropsInherited => Check::Syntax,
            Canary::ExportFieldOffset
            | Canary::ExportMirMove
            | Canary::ExportStaleRecord
            | Canary::ExportRecordNotRestored
            | Canary::ExportStaleShard => Check::Export,
            Canary::FrontOverflowUnchecked | Canary::FrontDropIgnoresMoves | Canary::FrontParallelOrderDrift => Check::Front,
            Canary::SimReducerKeepsEverything => Check::Reducer,
            Canary::OptMagicDivide | Canary::OptFoldCompareWrap => Check::Smt,
            Canary::OptFold
            | Canary::OptDce
            | Canary::OptCfg
            | Canary::OptSroa
            | Canary::OptGvn
            | Canary::OptInline
            | Canary::OptCond
            | Canary::OptLicm
            | Canary::OptUnroll
            | Canary::OptThread
            | Canary::LtoPruneIgnoresKeep
            | Canary::OptParallelStaleCost
            | Canary::OptSroaCopy
            | Canary::OptNoAlias
            | Canary::OptFill
            | Canary::OptClusterIgnoresOverlap
            | Canary::OptSinkCompareAfterUse
            | Canary::OptThreadExtremeIgnoresOrder
            | Canary::OptUnrollSideExitEscapes
            | Canary::OptUnrollRelativeOrder
            | Canary::FoldBaseEqIgnoresOffset
            | Canary::InlineSpecializedSiteIgnored
            | Canary::OptSroaAliasBounds
            | Canary::OptCopyFactCallArg
            | Canary::OptLoopUnrollVectorThread
            | Canary::FoldPtrWordLoadKeepsIndirect
            | Canary::ColdAlwaysInlineMarksCaller
            | Canary::FoldSelectKeepsAddressCondition
            | Canary::EarlyCfgSkipsFold
            | Canary::InlinePrunedSiteIgnored
            | Canary::MemcmpSkipsBranchUse
            | Canary::FoldKeepsEdgeDecidedSelect
            | Canary::FoldKeepsPtrDelta
            | Canary::CondIgnoresNonzeroRange
            | Canary::SimplifySkipsUnroll
            | Canary::GvnPreIgnoresJoinStores
            | Canary::FoldDropsTrappingEdge
            | Canary::FoldConstLaneIgnoresIndex
            | Canary::OptMinMaxIgnoresBias
            | Canary::FoldReduceSkipsLane
            | Canary::SimplifyUnrollsByteLoop
            | Canary::OptSroaSplitsFloatWord
            | Canary::OptByteScanSkipsPeel
            | Canary::OptCoalesceIgnoresSourceReach
            | Canary::OptCoalesceDropsDestOffset
            | Canary::OptParallelOrderDrift => Check::Opt,
            Canary::StoreKeyIgnoresInput
            | Canary::RootPrefixOfLongerDir
            | Canary::ManifestDropsEnv
            | Canary::VerifyKeepsDurations
            | Canary::VerifyIgnoresStdout
            | Canary::RemoteAcceptsWrongBlob
            | Canary::GcIgnoresIncremental
            | Canary::StoreForgetsScriptRuns
            | Canary::HostsetFollowsDevDeps
            | Canary::JsonSplitsSurrogates
            | Canary::JournalIgnoresCtime => Check::StoreKeys,
            Canary::MergedBranchSkipsAddend
            | Canary::Aarch64CasLseComparesClobbered
            | Canary::Aarch64LseRmwSkipsAdjust
            | Canary::Aarch64FlagAddIgnoresAddend
            | Canary::Aarch64NarrowShiftSkipsMask
            | Canary::Aarch64ReduceUnsignedAsSigned
            | Canary::Aarch64HeldConstantDropped
            | Canary::Aarch64InlineMoveGrouped
            | Canary::Aarch64ChainDropsSharedBlock => Check::Native,
            Canary::ObjectElfSymbolValue | Canary::Aarch64PairWindowAlias | Canary::Aarch64ColdBlockFallthrough => Check::Objects,
            Canary::VerifyParallelLastError | Canary::BinaryLosesMemflags => Check::IrModules,
            Canary::FncacheIgnoresCalleeDecl
            | Canary::FnidIgnoresNames
            | Canary::LtoFastKeepsUpstreamWeak
            | Canary::LtoFastSkipsDataRefs
            | Canary::LtoMiniDropsDataDefinitions
            | Canary::LtoRootsSkipHelperRelocs
            | Canary::BackendParallelOrder
            | Canary::LtoCrossCguIcfSpec
            | Canary::BackendShardStealSkip
            | Canary::ArchiveIcfLinkerGc
            | Canary::MultiCrateRlibLivePatch => Check::FunctionCache,
            Canary::Aarch64ExtendOption
            | Canary::X86EncodeRexBase
            | Canary::X86StencilHoleOffset
            | Canary::X86StencilPinnedWrites
            | Canary::Aarch64NeonQBit
            | Canary::Aarch64PairRegisters
            | Canary::Aarch64CrcPolynomial
            | Canary::Aarch64XarRotation
            | Canary::AsmA64FcvtTypes
            | Canary::AsmSibScale
            | Canary::AsmA64PairScale => Check::Encodings,
            Canary::AllocatorIgnoresClobbers
            | Canary::AllocatorBackEdgeLiveness
            | Canary::AllocatorIgnoresInactive
            | Canary::AllocatorSkipsClobberRestore
            | Canary::X86MirrorKeepsDefs
            | Canary::X86LayoutFallthrough
            | Canary::TemplateConstOffByOne
            | Canary::TemplateDebugBackEdgeLiveness
            | Canary::X86FramelessIncoming
            | Canary::X86RbpUnderFramePointer
            | Canary::X86LoadFoldPastStore
            | Canary::X86VectorConstantHalves
            | Canary::X86ByteShiftSkipsMask
            | Canary::X86ReduceSkipsStep
            | Canary::X86TailDuplicateFallthrough
            | Canary::X86ZextAliasesAnyValue
            | Canary::X86FrameRealign
            | Canary::X86MagicDivide
            | Canary::LocalSkipsGlobalStore
            | Canary::LocalInheritsAnyBlock
            | Canary::LocalPinsClobbered
            | Canary::Aarch64AbsorbsSharedAdd
            | Canary::Aarch64CarryBorrowNotInverted
            | Canary::Aarch64CarryKeptAcrossClobber
            | Canary::Aarch64KernelCarryDropped
            | Canary::Aarch64KernelBorrowDropped
            | Canary::Aarch64KernelMulCarryDropped
            | Canary::Aarch64KernelLtSigned
            | Canary::Aarch64KernelEqSkipsLimb
            | Canary::Aarch64KernelIsZeroSkipsLimb
            | Canary::Aarch64KernelShiftKeepsWide
            | Canary::Aarch64KernelSarFillsZero
            | Canary::Aarch64KernelFusedFlagInverted
            | Canary::Aarch64SelectKeepsInvertedFlags
            | Canary::Aarch64LoopPadKeepsFixups
            | Canary::KernelDivSkipsAddBack
            | Canary::KernelDivSaturatedDigitLow
            | Canary::KernelDivPowerMaskKeepsBit
            | Canary::KernelDivWordRemainderUnshifted
            | Canary::RegallocEdgeMoveCycle
            | Canary::RegallocRematLiveRangeSplit
            | Canary::AllocatorReloadKeepsClobbered => Check::Native,
            Canary::StoreKeyIgnoresExterns
            | Canary::ManifestIgnoresEnv
            | Canary::MonoCacheSkipsUses
            | Canary::DetachedRecordDropsInputs
            | Canary::NeutralDigestIgnoresText
            | Canary::NoopIgnoresTimes
            | Canary::FncacheIgnoresImmediates
            | Canary::DirectSkipsDependents
            | Canary::WorktreeKeepsUnits
            | Canary::RunIgnoresShape
            | Canary::IncrMultiCrateDepGraph
            | Canary::NativeLateFailureSkipsRerun => Check::Incremental,
            Canary::AssertIgnoresUnwind
            | Canary::BecomePlainCall
            | Canary::DarwinCompactLsdaBit
            | Canary::PreserveMostSaves
            | Canary::X86PreserveMostReturnSaved
            | Canary::Simd64HighLane => Check::RustPrograms,
            Canary::FlightIgnoresBusy
            | Canary::FlightWaitsUnbounded
            | Canary::FlightKeepsStaleLease
            | Canary::FlightNeverBreaks
            | Canary::FlightRecompilesCoalesced
            | Canary::FlightRestoresOtherManifest
            | Canary::FlightNestedWaits => Check::StoreKeys,
            Canary::RemoteBatchAcceptsTruncated
            | Canary::RemoteBatchIgnoresBounds
            | Canary::RemoteBatchIgnoresTrailing
            | Canary::RemoteBatchDropsStatus
            | Canary::RemoteBatchPacksOverBudget
            | Canary::RemoteShardIgnoresKey
            | Canary::RemoteShardByPosition
            | Canary::TierSkipsCoalescing
            | Canary::TierStoresUnchecked => Check::StoreKeys,
            Canary::NodeStartsUnlocked
            | Canary::NodeRestartsNever
            | Canary::NodeIgnoresStamp
            | Canary::NodeNoFallback
            | Canary::NodeExitDropsForwards
            | Canary::MeetTwoLiveHolders
            | Canary::MeetLeaseNeverExpires
            | Canary::MeetRecompilesUploaded
            | Canary::MeetReleasesBeforeUpload
            | Canary::MeetWaitsUnbounded
            | Canary::MeetSerializesMisses => Check::StoreKeys,
            Canary::RelocateAcceptsTokenText
            | Canary::RootsHeldSkipsHome
            | Canary::ScriptTreeLosesSlash
            | Canary::ScriptRootsDropHome
            | Canary::CasManifestOrderWrong
            | Canary::CasByteAccountingDrift
            | Canary::CasEvictsPinnedEntry
            | Canary::CasHotCacheGhostEntry
            | Canary::CasHotCacheBudgetExceeded
            | Canary::CasKeepAliveStaleReuse
            | Canary::CasKeepAlivePoolOverflow
            | Canary::StoreLz4CorruptLength => Check::StoreKeys,
            Canary::TargetConfigDropsFeatures
            | Canary::Aarch64PreserveNoneOrder
            | Canary::Aarch64PreserveNoneSaves
            | Canary::LocalAllocatorUsedSkipsClobbers
            | Canary::Aarch64DarwinI128EvenPair
            | Canary::X86PreserveNoneNarrowArgs => Check::RustCrates,
        }
    }

    pub fn from_name(name: &str) -> Option<Canary> {
        if name == Canary::None.name() {
            return Some(Canary::None);
        }
        Canary::PLANTED.iter().copied().find(|canary| canary.name() == name)
    }

    pub fn needs_host(self) -> Option<&'static str> {
        match self {
            Canary::Aarch64PreserveNoneOrder
            | Canary::Aarch64PreserveNoneSaves
            | Canary::Aarch64CasLseComparesClobbered
            | Canary::Aarch64LseRmwSkipsAdjust
            | Canary::Aarch64FlagAddIgnoresAddend
            | Canary::Aarch64NarrowShiftSkipsMask
            | Canary::Aarch64ReduceUnsignedAsSigned
            | Canary::Aarch64HeldConstantDropped
            | Canary::Aarch64InlineMoveGrouped
            | Canary::Aarch64ChainDropsSharedBlock => (!cfg!(target_arch = "aarch64")).then_some("aarch64"),
            Canary::DarwinCompactLsdaBit | Canary::Aarch64DarwinI128EvenPair => {
                (!cfg!(all(target_arch = "aarch64", target_os = "macos"))).then_some("aarch64 macOS")
            }
            Canary::LinkRelativeAddend
            | Canary::LinkPatchSkipsTrampolines
            | Canary::LinkPatchKeepsChangedFunction
            | Canary::LinkPatchKeepsStaleRelocations
            | Canary::LinkPatchStaleBuildId
            | Canary::LinkPatchNeutralizesNobits
            | Canary::TemplateSlotEarlyReuse
            | Canary::TemplateKeepIgnoresUses
            | Canary::TemplateRedZoneRbpSlots
            | Canary::TemplateConstOffByOne
            | Canary::TemplateDebugBackEdgeLiveness
            | Canary::X86ForwardWrongTarget
            | Canary::X86MirrorKeepsDefs
            | Canary::X86LayoutFallthrough
            | Canary::X86FramelessIncoming
            | Canary::X86RbpUnderFramePointer
            | Canary::X86LoadFoldPastStore
            | Canary::X86VectorConstantHalves
            | Canary::X86ByteShiftSkipsMask
            | Canary::X86ReduceSkipsStep
            | Canary::X86TailDuplicateFallthrough
            | Canary::X86ZextAliasesAnyValue
            | Canary::X86FrameRealign
            | Canary::X86MagicDivide
            | Canary::MergedBranchSkipsAddend
            | Canary::X86PreserveNoneNarrowArgs
            | Canary::X86PreserveMostReturnSaved => (!cfg!(all(target_arch = "x86_64", target_os = "linux"))).then_some("x86_64 Linux"),
            Canary::DirectSkipsDependents | Canary::WorktreeKeepsUnits | Canary::NativeLateFailureSkipsRerun => {
                (!cfg!(target_os = "linux")).then_some("Linux")
            }
            _ => None,
        }
    }

    fn index(self) -> u32 {
        match self {
            Canary::None => 0,
            planted => {
                let position = Canary::PLANTED
                    .iter()
                    .position(|candidate| *candidate == planted)
                    .expect("canary is planted");
                u32::try_from(position).expect("canary count fits u32") + 1
            }
        }
    }
}

static ARMED: AtomicU32 = AtomicU32::new(0);

pub fn arm(canary: Canary) {
    let previous = ARMED.swap(canary.index(), Ordering::SeqCst);
    assert!(previous == 0 || previous == canary.index(), "a process arms at most one canary");
}

#[inline]
pub fn armed(canary: Canary) -> bool {
    assert!(canary != Canary::None);
    let index = ARMED.load(Ordering::Relaxed);
    index != 0 && index == canary.index()
}

pub fn armed_canary() -> Canary {
    match ARMED.load(Ordering::Relaxed) {
        0 => Canary::None,
        index => Canary::PLANTED[usize::try_from(index - 1).expect("index fits usize")],
    }
}
