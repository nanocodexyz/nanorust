#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum N {
    File,
    Attr,
    InnerAttr,
    DocAttr,
    AttrEq,
    Vis,
    Generics,
    LifetimeParam,
    TypeParam,
    ConstParam,
    WhereClause,
    WherePred,
    TraitBound,
    LifetimeBound,
    UseBound,
    Path,
    PathSeg,
    GenericArgs,
    ParenArgs,
    Constraint,
    ConstArg,
    Lifetime,
    Param,
    ClosureParam,
    SelfParam,
    Variadic,
    RetTy,
    NamedField,
    TupleField,
    Variant,
    Discriminant,
    Block,
    Arm,
    Guard,
    Label,
    MacArgs,
    UseTree,
    FieldInit,
    FieldPat,
    StructBase,
    Abi,
    ForBinder,
    TraitRef,
    FieldsRest,
    ItemFn,
    ItemStruct,
    ItemEnum,
    ItemUnion,
    ItemTrait,
    ItemTraitAlias,
    ItemImpl,
    ItemType,
    ItemMod,
    ItemUse,
    ItemExternCrate,
    ItemExternBlock,
    ItemStatic,
    ItemConst,
    ItemMacroRules,
    ItemMacro,
    ItemMacCall,
    StmtLet,
    StmtExpr,
    StmtSemi,
    StmtEmpty,
    StmtItem,
    StmtMac,
    LetElse,
    ExprLit,
    ExprPath,
    ExprUnary,
    ExprBinary,
    ExprAssign,
    ExprAssignOp,
    ExprCast,
    ExprRange,
    ExprCall,
    ExprMethod,
    ExprField,
    ExprIndex,
    ExprTry,
    ExprAwait,
    ExprRef,
    ExprParen,
    ExprTuple,
    ExprArray,
    ExprRepeat,
    ExprStruct,
    ExprBlock,
    ExprAsync,
    ExprGen,
    ExprConstBlock,
    ExprTryBlock,
    ExprIf,
    ExprLet,
    ExprMatch,
    ExprWhile,
    ExprLoop,
    ExprFor,
    ExprClosure,
    ExprReturn,
    ExprBreak,
    ExprContinue,
    ExprYield,
    ExprBecome,
    ExprMac,
    ExprUnderscore,
    ExprBuiltin,
    ExprBox,
    ExprYeet,
    PatWild,
    PatIdent,
    PatLit,
    PatRange,
    PatPath,
    PatTupleStruct,
    PatStruct,
    PatTuple,
    PatSlice,
    PatRef,
    PatBox,
    PatOr,
    PatRest,
    PatParen,
    PatMac,
    PatMissing,
    TyPath,
    TyRef,
    TyPtr,
    TySlice,
    TyArray,
    TyTuple,
    TyNever,
    TyInfer,
    TyFnPtr,
    TyImplTrait,
    TyDynTrait,
    TyBareTrait,
    TyParen,
    TyMac,
    TyTypeof,
    TyVarArgs,
    TyPin,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Category {
    Item,
    Expr,
    Pat,
    Ty,
    Stmt,
    Other,
}

impl N {
    pub fn category(self) -> Category {
        if self >= N::ItemFn && self <= N::ItemMacCall {
            Category::Item
        } else if self >= N::StmtLet && self <= N::StmtMac {
            Category::Stmt
        } else if self >= N::ExprLit && self <= N::ExprYeet {
            Category::Expr
        } else if self >= N::PatWild && self < N::PatMissing {
            Category::Pat
        } else if self >= N::TyPath && self <= N::TyPin {
            Category::Ty
        } else {
            Category::Other
        }
    }

    pub fn is_item(self) -> bool {
        self.category() == Category::Item
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub token: u32,
    pub what: &'static str,
}

#[derive(Default)]
pub struct Ast {
    pub kind: Vec<N>,
    pub lo: Vec<u32>,
    pub hi: Vec<u32>,
    pub size: Vec<u32>,
    pub error: Option<ParseError>,
    pub delimiters: Vec<crate::token::T>,
}

impl Ast {
    pub fn clear(&mut self) {
        self.kind.clear();
        self.lo.clear();
        self.hi.clear();
        self.size.clear();
        self.error = None;
        self.delimiters.clear();
    }

    pub fn root(&self) -> u32 {
        assert!(!self.kind.is_empty());
        self.kind.len() as u32 - 1
    }

    pub fn first_descendant(&self, node: u32) -> u32 {
        node + 1 - self.size[node as usize]
    }

    pub fn children(&self, node: u32, out: &mut Vec<u32>) {
        out.clear();
        let first = self.first_descendant(node);
        let mut child = node;
        while child > first {
            child -= 1;
            out.push(child);
            child = self.first_descendant(child);
        }
        out.reverse();
    }
}
